import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s26761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1294469) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 136351119769646) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461298454544) (lf 1022418280012775438) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 108861583835156) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1138699) (lf 17046683653) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 136353267253326) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 1022418282294476848) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456473) (lf 7969741125347505913888) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 1135030260460388448) (lf 10403111059) (lf 10403111059)) (node (lf 12685090993) (lf 1135033558256894006) (lf 12685090993) (lf 12685090993)) (node (lf 12986944727638820388896) (lf 8559982881516640485388) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473693) (lf 104464745218086) (lf 3473693) (lf 3473693))) (node (node (lf 6241624091) (lf 1135009371282964538) (lf 6241624091) (lf 6241624091)) (node (lf 13893214411) (lf 1117005965339426894) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 8117315068041846112270) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 127556100358206) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 126454441230341) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 9298167915131978907694) (lf 3959808043) (lf 3959808043)) (node (lf 8265082710607389065360) (lf 15234924564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974931) (lf 7010609507207108591638) (lf 974931) (lf 974931))) (node (node (lf 630797) (lf 139646903238710) (lf 630797) (lf 630797)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 1117015867454455960) (lf 990895280369664060) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2072701) (lf 7674737335355692335136) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 1144040757645852677) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 96766418878476) (lf 1859747) (lf 1859747)) (node (lf 3506477) (lf 107763951239216) (lf 3506477) (lf 3506477))) (node (node (lf 88521357582479) (lf 1080977170870698062) (lf 88521357582479) (lf 88521357582479)) (node (lf 100344827939107644646129676) (lf 1144046255204073556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 127552879132686) (lf 1859755) (lf 1859755)) (node (lf 3359079) (lf 127558113624156) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1613957) (lf 1089590) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 15435874358) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 1022425977399590938) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019663920054450) (lf 8117288053041151606810) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842271574581174406) (lf 1117004866834595916) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855787295844155546) (lf 136355548954736) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389369941) (lf 15235416144) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529086) (lf 96768029491236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972959257) (lf 1144009973467955246) (lf 5972959257) (lf 5972959257)) (node (lf 118211393151171) (lf 1008918473160163404) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 8560172032700990390284) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 7674701321951836094524) (lf 3440955) (lf 3440955))) (node (node (lf 15100813465) (lf 1117010365936238678) (lf 15100813465) (lf 15100813465)) (node (lf 8707800064226900869260) (lf 9372026976508780085344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 6936696429023057936404) (lf 16980484301) (lf 16980484301)) (lf 3539313))) (node (node (node (lf 1106053) (lf 15033475168) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 113263388508236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384967) (lf 1044959918857977888) (lf 14564384967) (lf 14564384967)) (node (lf 8523800663) (lf 7969849208440028119066) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 126452897726548) (lf 14026940559) (lf 14026940559)) (node (lf 12819325103) (lf 123151745450038) (lf 12819325103) (lf 12819325103)) (node (lf 2089167) (lf 5903624713299868942348) (lf 2089167) (lf 2089167)) (node (lf 3260681) (lf 8117360117232259432486) (lf 3260681) (lf 3260681))) (node (node (lf 10671579283) (lf 113260301500470) (lf 10671579283) (lf 10671579283)) (node (lf 5973352521) (lf 1144026463994675276) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 7305586271203111387150) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440973) (lf 120958896275516) (lf 3440973) (lf 3440973))) (node (node (lf 88858040197222780681601030) (lf 1144040759793533030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448463) (lf 1022408384273760268) (lf 14027448463) (lf 14027448463)) (node (lf 16175194287) (lf 96766955749396) (lf 16175194287) (lf 16175194287)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 102265185689658) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 1008901980485500974) (lf 11879653543) (lf 11879653543)) (node (lf 132505178595529) (lf 15234875406) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 120956211920916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5033287691) (lf 113254932594693) (lf 5033287691) (lf 5033287691)) (node (lf 34638441930791) (lf 15033172052) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 1022425978875985968) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238713) (lf 8117360113933724549152) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 126452897726564) (lf 14161240211) (lf 14161240211)) (node (lf 855787295642878112) (lf 7600977394952135344186) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101272273) (lf 7010483400919983849484) (lf 15101272273) (lf 15101272273)) (node (lf 3277089) (lf 114360350015526) (lf 3277089) (lf 3277089))) (node (node (lf 4093911053) (lf 963882481047224396) (lf 4093911053) (lf 4093911053)) (node (lf 1695947) (lf 123152013983828) (lf 1695947) (lf 1695947)) (node (lf 909355) (lf 8117360104038119899150) (lf 909355) (lf 909355)) (node (lf 3318163) (lf 8117504248913009967172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 138549069316101) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 9298194936729743179822) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 104463671476246) (lf 679987) (lf 679987))) (node (node (lf 112159850864772) (lf 102261292744711) (lf 112159850864772) (lf 112159850864772)) (node (lf 94905178124558541550665754) (lf 131956428636256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 15235268670) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 8117504229121800667168) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963853893275631750) (lf 95668115259438) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681079912863791333380) (lf 9298167921729048674362) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598382910851810972958756) (lf 7010609501709550452748) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457327) (lf 120958090969136) (lf 3457327) (lf 3457327))) (node (node (lf 10671579287) (lf 117658348077140) (lf 10671579287) (lf 10671579287)) (node (lf 121509793849485) (lf 8855446079352376918102) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194661) (lf 82473304375316) (lf 7584194661) (lf 7584194661)) (lf 3309929))) (node (node (node (lf 581639) (lf 13690830853) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 17046683702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632852) (lf 1044959918455324698) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 7969741122048971030554) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214731791) (lf 113256409186309) (lf 2214731791) (lf 2214731791)) (node (lf 499771) (lf 139654620758136) (lf 499771) (lf 499771)) (node (lf 16980353229) (lf 15235481688) (lf 16980353229) (lf 16980353229)) (node (lf 17114783935) (lf 7010609514903689986084) (lf 17114783935) (lf 17114783935))) (node (node (lf 12416393367) (lf 13825720398) (lf 12416393367) (lf 12416393367)) (node (lf 8486430125394151096454) (lf 1117004865827668044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 114358605185036) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309887) (lf 104466221613116) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 1035951070201561184) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1144046255204073572) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 8117288049742616723476) (lf 8523751535) (lf 8523751535)) (lf 3473779))) (node (node (node (lf 1646727) (lf 819207) (lf 1646727) (lf 1646727)) (node (lf 7583703081) (lf 13691027532) (lf 7583703081) (lf 7583703081)) (node (lf 14430134423) (lf 1022421580024102948) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 107762474844186) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 136348502523988) (lf 11879587985) (lf 11879587985)) (node (lf 17114325167) (lf 1008923970718318646) (lf 17114325167) (lf 17114325167)) (node (lf 14430101663) (lf 7010429357724455305228) (lf 14430101663) (lf 14430101663)) (node (lf 3244303) (lf 7231952430489609371686) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 10604019766) (lf 12550627475) (lf 12550627475)) (node (lf 14027399367) (lf 9298276018015710412876) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 7969687072256372719630) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440975) (lf 8117450202418946539582) (lf 3440975) (lf 3440975))) (node (node (lf 8486285992611741450374) (lf 1135043456143425656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714383) (lf 1022425976460066828) (lf 16040714383) (lf 16040714383)) (node (lf 17114718415) (lf 7231970434992514236436) (lf 17114718415) (lf 17114718415)) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 10603888645) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 9150422825756193669166) (lf 12416524453) (lf 12416524453)) (node (lf 123709085556937) (lf 1022418280415428628) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 7969714098252183502870) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13624254603) (lf 117653515976709) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 16643981396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 15235153968) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933496) (lf 7010609512704666730528) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182981044251920580612) (lf 138547391594596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104465954111648) (lf 8855355991966666555450) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961569) (lf 7231862344203410636812) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 8117396151526836600880) (lf 3162407) (lf 3162407))) (node (node (lf 6241296397) (lf 1117004868378099788) (lf 6241296397) (lf 6241296397)) (node (lf 51132727140421) (lf 1144037459110920276) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 103363622961166) (lf 1958125) (lf 1958125)) (node (lf 3473761) (lf 114362497499206) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7158066364012550996100) (lf 11678031918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984269) (lf 9372062977818008420398) (lf 2885984269) (lf 2885984269)) (node (lf 1728707) (lf 1022431474689376278) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 114359276273686) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723237347941498886) (lf 927853682484691020) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105016045559979) (lf 15435874404) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555767885) (lf 1022435875957178438) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104127525053) (lf 127554087092256) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1677910037) (lf 95668115505198) (lf 1677910037) (lf 1677910037)) (node (lf 112163408068740) (lf 9150666026733141884986) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798918) (lf 103363488743436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 7674701319752812838968) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 131951999451220) (lf 12819095703) (lf 12819095703)) (node (lf 121510062301325) (lf 1144031961552814166) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 6936669407425293664276) (lf 8389501029) (lf 8389501029)) (lf 3506539))) (node (node (node (lf 1630343) (lf 13825515598) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 117660227125306) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 1022413883174158368) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 96767358402586) (lf 16980582645) (lf 16980582645))) (node (node (lf 3288473613) (lf 117653516222469) (lf 3288473613) (lf 3288473613)) (node (lf 16980091067) (lf 112155823800374) (lf 16980091067) (lf 16980091067)) (node (lf 1843407) (lf 15571116136) (lf 1843407) (lf 1843407)) (node (lf 3416479) (lf 8560145024297365651492) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 1294436) (lf 14563877013) (lf 14563877013)) (node (lf 1646665) (lf 9150548943038434689100) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 6124985643284297842702) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 8560172059089269456956) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 126454441230436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 43435743043599) (lf 9298276037806919712880) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 7231862348601457147924) (lf 7449927759) (lf 7449927759)) (lf 3408249))) (node (node (node (lf 1646725) (lf 16107044869) (lf 1646725) (lf 1646725)) (node (lf 11879702673) (lf 138552156323916) (lf 11879702673) (lf 11879702673)) (node (lf 9076770979996205891734) (lf 1022413883576811558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 118757591285786) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 1035945568885194757) (lf 1204243) (lf 1204243)) (node (lf 140200551768223) (lf 123152013983798) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843297) (lf 8559955859918876213260) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 101166210285606) (lf 3326229) (lf 3326229))) (node (node (lf 2214813709) (lf 139648580960310) (lf 2214813709) (lf 2214813709)) (node (lf 14564270277) (lf 963883576666538062) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621465800) (lf 6493974567954688507918) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375445) (lf 108864402407486) (lf 3375445) (lf 3375445))) (node (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 62127843434573) (lf 1044959917515800588) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 103364025614356) (lf 1974385) (lf 1974385)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 117658348478550) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 1035923578652622894) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579089) (lf 1022431474555158548) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 91269531746326) (lf 958563) (lf 958563))) (node (node (lf 11476885643) (lf 126452763508790) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058262794264) (lf 14362116182) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1008925627905540248) (lf 15235219512) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121530463204868280) (lf 8117423164328507850784) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10201768068) (lf 1117019159478976517) (lf 10201768068) (lf 10201768068)) (node (lf 13356277955) (lf 927843784531230778) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 91268860657676) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 103365904662576) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020239884300) (lf 963883580558852174) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 100344827939109294114947140) (lf 1080990361923141716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 108861181181966) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 118761215164496) (lf 3391845) (lf 3391845)))) (node (node (node (lf 565253) (lf 1008901983103090734) (lf 565253) (lf 565253)) (node (lf 4093943821) (lf 688182) (lf 4093943821) (lf 4093943821)) (node (lf 51133264076869) (lf 1022405086678351898) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 6493974574551758274586) (lf 2023603) (lf 2023603))) (node (node (lf 113811198828687) (lf 112159112331340) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916399583387) (lf 17046683748) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 1022435876628267088) (lf 6510321741) (lf 6510321741)) (node (lf 139104060407996) (lf 6789194542823244169252) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 2214797333) (lf 1035923582410866734) (lf 2214797333) (lf 2214797333)) (node (lf 98530627489893313900199942) (lf 927853680135880780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 8560145011103226118156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227961) (lf 120958627840056) (lf 3227961) (lf 3227961))) (node (node (lf 1297089471455625232) (lf 1008923974879150166) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 130305886822541) (lf 1144037459110953056) (lf 130305886822541) (lf 130305886822541)) (node (lf 1024109) (lf 8559982885914686996500) (lf 1024109) (lf 1024109)) (lf 3441009))) (node (node (node (lf 598021) (lf 14362001413) (lf 598021) (lf 598021)) (node (lf 7010555477762724118670) (lf 131953878499386) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788950) (lf 1022425977802244128) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147495) (lf 7969840201240773361690) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 123154362794068) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705591) (lf 963883575726948406) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101255839) (lf 7969633027961332547596) (lf 15101255839) (lf 15101255839)) (node (lf 3383707) (lf 118758262374436) (lf 3383707) (lf 3383707))) (node (node (lf 7969822190145161576596) (lf 16912728188) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7047028807) (lf 9371954907919625748556) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 81373390077966) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211591) (lf 8117504244514963456060) (lf 3211591) (lf 3211591))) (node (node (lf 11074289796) (lf 139648580960356) (lf 11074289796) (lf 11074289796)) (node (lf 114912858300559) (lf 1022399588180606988) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 7010510426915794632724) (lf 7449731119) (lf 7449731119)) (lf 3219847))) (node (node (node (lf 1384601) (lf 16644104312) (lf 1384601) (lf 1384601)) (node (lf 1080961229026295952) (lf 123159127523406) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287348809) (lf 1022435873809694758) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 90170691190816) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 1144031962157006934) (lf 10134659219) (lf 10134659219)) (node (lf 12819341473) (lf 1144037459110920246) (lf 12819341473) (lf 12819341473)) (node (lf 53332287299617) (lf 6789095450437302304780) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 7674701309857208188966) (lf 3293463) (lf 3293463))) (node (node (lf 4093861909) (lf 1008908581716361274) (lf 4093861909) (lf 4093861909)) (node (lf 15638143177) (lf 1008919572940324942) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579047833768) (lf 7010501416418004992014) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408215) (lf 8117540274411494113342) (lf 3408215) (lf 3408215))) (node (node (lf 7046766631) (lf 123156980039726) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 1022405085873045518) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 8560145015501272629268) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060139013))))) (node (node (node (node (node (lf 155653) (lf 1294471) (lf 155653) (lf 155653)) (node (lf 7046832169) (lf 138550143057966) (lf 7046832169) (lf 7046832169)) (node (lf 101553901350691461164236816) (lf 1022425976594284558) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856721) (lf 8117504222524730900500) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1006739467) (lf 17046741118) (lf 1006739467) (lf 1006739467)) (node (lf 102266595197074) (lf 138552290541646) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769417) (lf 1022420481317765168) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456441) (lf 91270202834976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 1144037459715145824) (lf 12013723795) (lf 12013723795)) (node (lf 12685090977) (lf 1117024657037197366) (lf 12685090977) (lf 12685090977)) (node (lf 15101305049) (lf 84671790792716) (lf 15101305049) (lf 15101305049)) (node (lf 3490077) (lf 107763280150566) (lf 3490077) (lf 3490077))) (node (node (lf 2214764557) (lf 1144016570537721914) (lf 2214764557) (lf 2214764557)) (node (lf 13758980291) (lf 9150621001731984375886) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 91268994875406) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 7674737355146901635140) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597575) (lf 126454441500774) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 9371954891426951331886) (lf 11745452195) (lf 11745452195)) (node (lf 8855446076609906966672) (lf 1022401787874983958) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 8117414151631694954518) (lf 974899) (lf 974899))) (node (node (lf 79174300680324) (lf 139647037456438) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810643) (lf 15235252284) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 7969885240535582031904) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10256777044238889312262) (lf 1144040758250029158) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 55531042054213) (lf 1008908577824047162) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 6936804511016068513804) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 108863462883376) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 1117005967889727566) (lf 10805829783) (lf 10805829783)) (node (lf 100344827939109294114897932) (lf 1135043453861691476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1663147) (lf 5903633724897170210836) (lf 1663147) (lf 1663147)) (lf 3408231))) (node (node (node (lf 122887) (lf 12482723845) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 16107044918) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 1022431474957811738) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 87971265249306) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574514024582) (lf 113255335444485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 846779546229620890) (lf 138554572243056) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8389369933) (lf 1022438076188426328) (lf 8389369933) (lf 8389369933)) (node (lf 1720444884832141374) (lf 7969822192339821985828) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5973155865) (lf 1294390) (lf 5973155865) (lf 5973155865)) (node (lf 127008023044291) (lf 112156897607756) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 107761535320076) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 7969849227131725791292) (lf 3473723) (lf 3473723))) (node (node (lf 15100813457) (lf 1135024764445753430) (lf 15100813457) (lf 15100813457)) (node (lf 8707854109071898132620) (lf 9372081019704308629600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138554573168844) (lf 7010483405318030360596) (lf 138554573168844) (lf 138554573168844)) (lf 3359091))) (node (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 13690896460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577667287) (lf 15235022880) (lf 16577667287) (lf 16577667287)) (node (lf 8523800631) (lf 8117423161029972967450) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 131948912214021) (lf 10805715085) (lf 10805715085)) (node (lf 12819325087) (lf 6711574582) (lf 12819325087) (lf 12819325087)) (node (lf 1695903) (lf 6051198665889813790732) (lf 1695903) (lf 1695903)) (node (lf 3293449) (lf 8560081975002093977638) (lf 3293449) (lf 3293449))) (node (node (lf 102815008776331) (lf 10603888694) (lf 102815008776331) (lf 102815008776331)) (node (lf 7047094345) (lf 8855473095452583051340) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803303) (lf 82472901722126) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 127555966140476) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 1117024659587399792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197967) (lf 1022418279878557708) (lf 13893197967) (lf 13893197967)) (node (lf 17114718439) (lf 6936804515414115024916) (lf 17114718439) (lf 17114718439)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 112160790339660) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 95664222945326) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353743) (lf 1022401787740766228) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 127553281785876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9597722763) (lf 113258623778870) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 819284) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297449857048) (lf 1022431476434206768) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905641107641) (lf 96767761055776) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7748434236364146507923) (lf 131950321729636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466222612656) (lf 918836584202731578) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101272225) (lf 7674566187574735667212) (lf 15101272225) (lf 15101272225)) (node (lf 3178789) (lf 118758396592166) (lf 3178789) (lf 3178789))) (node (node (lf 6241394701) (lf 1008918477321011276) (lf 6241394701) (lf 6241394701)) (node (lf 1663171) (lf 1035951066443415636) (lf 1663171) (lf 1663171)) (node (lf 811051) (lf 96766553096206) (lf 811051) (lf 811051)) (node (lf 3375457) (lf 114362363281476) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 138549069406332) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 9371981913024715604014) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 1022413882503069718) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 107762206408726) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171471) (lf 1035930177802911802) (lf 1171471) (lf 1171471)) (node (lf 94905178115550791936065562) (lf 136354475212896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1663131) (lf 1022425980218163268) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 114359947362336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963857191877664902) (lf 837765198806204462) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97926681115941660810297348) (lf 9371954898024021098554) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 7969840193544191967244) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 127555160834096) (lf 3178801) (lf 3178801))) (node (node (lf 10671579279) (lf 123155906297940) (lf 10671579279) (lf 10671579279)) (node (lf 121510062301381) (lf 9298167937122211463254) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389533805) (lf 5903651739295679725588) (lf 8389533805) (lf 8389533805)) (lf 3359083))) (node (node (node (lf 1171591) (lf 13691297868) (lf 1171591) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 112162668904506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974708232082422267924) (lf 15234973722) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 91269800181786) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 1035941170838618117) (lf 3288473615) (lf 3288473615)) (node (lf 8389107771) (lf 139654889193596) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218701) (lf 1044959922884509788) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114718399) (lf 103365099356196) (lf 17114718399) (lf 17114718399))) (node (node (lf 14563877015) (lf 1294420) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 1144026463994544204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 118756651761676) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 7674728343549600366652) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1080987066475348064) (lf 11476983971) (lf 11476983971)) (node (lf 44535523139655) (lf 1144050653250650212) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 87970862596116) (lf 7584211023) (lf 7584211023)) (lf 3506547))) (node (node (node (lf 1187973) (lf 1106020) (lf 1187973) (lf 1187973)) (node (lf 7583703057) (lf 126457528238156) (lf 7583703057) (lf 7583703057)) (node (lf 16577650887) (lf 1022425978070679588) (lf 16577650887) (lf 16577650887)) (node (lf 17114800375) (lf 108861986488346) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 139646903238740) (lf 14027071633) (lf 14027071633)) (node (lf 17114325151) (lf 117654455762998) (lf 17114325151) (lf 17114325151)) (node (lf 17114521759) (lf 7231790286609372577804) (lf 17114521759) (lf 17114521759)) (node (lf 3260687) (lf 7674674288259443916838) (lf 3260687) (lf 3260687))) (node (node (lf 12550627467) (lf 131951999451190) (lf 12550627467) (lf 12550627467)) (node (lf 14564270279) (lf 1008919572671791182) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915945) (lf 8117261024846317568014) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244369) (lf 107764890763326) (lf 3244369) (lf 3244369))) (node (node (lf 1035920284480454790) (lf 1144050655398183032) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781587041621250719886) (lf 1022431474018287628) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 7969840197942238478356) (lf 17114718383) (lf 17114718383)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604290132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 918829988206706734) (lf 15637749925) (lf 15637749925)) (node (lf 132505178579145) (lf 1022420479438716948) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367650955440) (lf 87970996813846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403045515) (lf 117656670355510) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 16912449620) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 1022421581366280248) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 8117414157129253093408) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 83572884127876) (lf 138547525812324) (lf 83572884127876) (lf 83572884127876)) (node (lf 103366442483872) (lf 9371864826031473524794) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890896033) (lf 90169349013516) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 8560118009296671146032) (lf 3227943) (lf 3227943))) (node (node (lf 6241624085) (lf 1135019266887614540) (lf 6241624085) (lf 6241624085)) (node (lf 44535388872717) (lf 126450683117652) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 8117423154432903200782) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 8117540278809540624454) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106501) (lf 927837185984806917) (lf 106501) (lf 106501)) (node (lf 4094042149) (lf 12482723894) (lf 4094042149) (lf 4094042149)) (node (lf 1728659) (lf 1022438071759241238) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 118757322850326) (lf 2007219) (lf 2007219))) (node (node (lf 9961593105863934074886) (lf 112155823800325) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105016045559963) (lf 16107044964) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 1022438074980466758) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104597410012) (lf 6789149506826970382372) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2214797335) (lf 963865988372807726) (lf 2214797335) (lf 2214797335)) (node (lf 112163609419908) (lf 9298239979323086733370) (lf 112163609419908) (lf 112163609419908)) (node (lf 108203214782563847118798886) (lf 7231979437793722482700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 104465953177656) (lf 3424567) (lf 3424567))) (node (node (lf 7010483411371519295630) (lf 136350046027860) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 130306155323533) (lf 9150666042126304673878) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7010456383720266088468) (lf 7315693645) (lf 7315693645)) (lf 3285391))) (node (node (node (lf 139269) (lf 13825064967) (lf 139269) (lf 139269)) (node (lf 131403519221927) (lf 123157785346106) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106587159) (lf 1022418281220735008) (lf 48934106587159) (lf 48934106587159)) (node (lf 16913465589) (lf 6936804518712649908250) (lf 16913465589) (lf 16913465589))) (node (node (lf 5435957261) (lf 117656670355540) (lf 5435957261) (lf 5435957261)) (node (lf 16912982202) (lf 963882476215304246) (lf 16912982202) (lf 16912982202)) (node (lf 2089185) (lf 5903597691702104670220) (lf 2089185) (lf 2089185)) (node (lf 3449251) (lf 104464611000356) (lf 3449251) (lf 3449251))) (node (node (lf 12416458905) (lf 15436333158) (lf 12416458905) (lf 12416458905)) (node (lf 4899528773) (lf 9371909871923351961676) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 7010429358823966933006) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 107764756545596) (lf 3260741) (lf 3260741))) (node (node (lf 10773348921001831055364) (lf 131951999451236) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920481182758551622) (lf 9372063014101892137072) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 8117306064141126238228) (lf 7449927727) (lf 7449927727)) (lf 3424633))) (node (node (node (lf 1253521) (lf 16107217008) (lf 1253521) (lf 1253521)) (node (lf 16174686383) (lf 139651667968076) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 1022418281623388198) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 120956614574106) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 1035945571099918422) (lf 1543675923) (lf 1543675923)) (node (lf 1144019321196232862) (lf 1035951066443415606) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332555800657) (lf 81373255860236) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162391) (lf 7010609516003201613862) (lf 3162391) (lf 3162391))) (node (node (lf 4093911067) (lf 918836589168787514) (lf 4093911067) (lf 4093911067)) (node (lf 15638012101) (lf 8486466157483194499150) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621465768) (lf 7674566188674247294990) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424597) (lf 8117504245614475083838) (lf 3424597) (lf 3424597))) (node (node (lf 2751782949) (lf 112161863598126) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434569) (lf 15234859020) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 7231979442191768993812) (lf 62129856913489) (lf 62129856913489)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 123155906617440) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1080959575597416494) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 1022435872601735188) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 96767089967126) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 126452897726518) (lf 13624369291) (lf 13624369291)) (node (lf 16711622825) (lf 126458199326806) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570648) (lf 1022421581634715708) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1024123) (lf 8560145022098342395936) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 1117019160351539302) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 8855364999165921312826) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 7231916387398939181068) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 8117423173124600873008) (lf 3391789) (lf 3391789))) (node (node (lf 88521357615255) (lf 1008919576832639054) (lf 88521357615255) (lf 88521357615255)) (node (lf 100344237589254090412032012) (lf 1117019159478976596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 114358739402766) (lf 1958091) (lf 1958091)) (node (lf 3424613) (lf 120960238452816) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155205) (lf 1035923578652311557) (lf 1155205) (lf 1155205)) (node (lf 11068532865974057385996) (lf 14362001462) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 64327672078421) (lf 1022413882771505178) (lf 64327672078421) (lf 64327672078421)) (node (lf 1859795) (lf 6936696432321592819738) (lf 1859795) (lf 1859795))) (node (node (lf 6420178585566483398790) (lf 112159246549068) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402717) (lf 1022438075651555408) (lf 8389402717) (lf 8389402717)) (node (lf 1139544861982818492) (lf 7010555471708161441828) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 3825410069) (lf 1080959578684653614) (lf 3825410069) (lf 3825410069)) (node (lf 98531217785703672605851654) (lf 9150512914241415659596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 104463000387596) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309881) (lf 127555697705016) (lf 3309881) (lf 3309881))) (node (node (lf 10805829785) (lf 117658348191830) (lf 10805829785) (lf 10805829785)) (node (lf 130306960629901) (lf 9298194964217533874272) (lf 130306960629901) (lf 130306960629901)) (node (lf 893005) (lf 84672327663636) (lf 893005) (lf 893005)) (lf 3457393))) (node (node (node (lf 204817) (lf 14362386518) (lf 204817) (lf 204817)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 1022431475360464928) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 8117414153830718210074) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 9060515924) (lf 9731956877) (lf 9731956877)) (node (lf 69823216705583) (lf 1008919572671742006) (lf 69823216705583) (lf 69823216705583)) (node (lf 1761487) (lf 8117206980551277395980) (lf 1761487) (lf 1761487)) (node (lf 3178761) (lf 120957285662756) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 17046945918) (lf 1269787) (lf 1269787)) (node (lf 5436416069) (lf 1035940071327170636) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 5903633721598635327502) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260743) (lf 114361826410556) (lf 3260743) (lf 3260743))) (node (node (lf 11275640964) (lf 1080990365010231398) (lf 11275640964) (lf 11275640964)) (node (lf 14027448519) (lf 1022401787203895308) (lf 14027448519) (lf 14027448519)) (node (lf 16175194343) (lf 91269397528596) (lf 16175194343) (lf 16175194343)) (lf 3375485))) (node (node (node (lf 1646745) (lf 16912449541) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 13825245262) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1022438072832983078) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 6494001599448057430048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 1035951066443415557) (lf 10403094675) (lf 10403094675)) (node (lf 12819308721) (lf 126450683117622) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401323098192) (lf 6936669403027247153164) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326231) (lf 7969849215037097885734) (lf 3326231) (lf 3326231))) (node (node (lf 6241345557) (lf 102265185402938) (lf 6241345557) (lf 6241345557)) (node (lf 5302231115) (lf 8855446074954330406990) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621220008) (lf 7969732108252646506510) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3424599) (lf 8560262132181328658494) (lf 3424599) (lf 3424599))) (node (node (lf 3288670245) (lf 11677761582) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192777) (lf 1022407284896333838) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 104463537258516) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 9060384773))))) (node (node (node (node (node (lf 548869) (lf 10604290102) (lf 548869) (lf 548869)) (node (lf 7046897705) (lf 139649654702126) (lf 7046897705) (lf 7046897705)) (node (lf 132505178595533) (lf 1022431474152505358) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 114359142055956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812045835) (lf 17046683655) (lf 1812045835) (lf 1812045835)) (node (lf 34638441930803) (lf 139651802185806) (lf 34638441930803) (lf 34638441930803)) (node (lf 103971162662587912732344344) (lf 1022421580829409328) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775325369) (lf 7674638256163890004000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 126450683117573) (lf 14161207443) (lf 14161207443)) (node (lf 12685025441) (lf 1144046255204073526) (lf 12685025441) (lf 12685025441)) (node (lf 15101305041) (lf 6493974566855176880140) (lf 15101305041) (lf 15101305041)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 4093911061) (lf 927853684028194892) (lf 4093911061) (lf 4093911061)) (node (lf 1679563) (lf 9150666037728258162766) (lf 1679563) (lf 1679563)) (node (lf 909411) (lf 7674638246268285353998) (lf 909411) (lf 909411)) (node (lf 3227993) (lf 7969885260326791331908) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204363) (lf 131951999639664) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 1135002771931299886) (lf 12550791339) (lf 12550791339)) (node (lf 8855446076609906933904) (lf 1022405086409916438) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 103364159832086) (lf 811091) (lf 811091))) (node (node (lf 918813498284261508) (lf 927843786745823290) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33539064487963) (lf 15033204832) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810635) (lf 972881979761164350) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 108862389141536) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118207768879251) (lf 1144050653720461432) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 8486511182484352008250) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 8117396131735627300876) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 114361021104176) (lf 3408175) (lf 3408175))) (node (node (lf 10805829775) (lf 1135020366399242318) (lf 10805829775) (lf 10805829775)) (node (lf 114912724082829) (lf 1144052852273938516) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986468854513834) (lf 6789077440436839301140) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3424615))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (node (lf 34637904994319) (lf 16643981366) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632900) (lf 1022435873004388378) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389599349) (lf 90170288537626) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 113258623828046) (lf 1187857) (lf 1187857)) (node (lf 855786745484361882) (lf 139654083887216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1044959922616074328) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884832075838) (lf 8117396144929766834212) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10268893333) (lf 12483543098) (lf 10268893333) (lf 10268893333)) (node (lf 127008023109831) (lf 1035940071327039564) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 108861046964236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 8117423179721670639676) (lf 3522875) (lf 3522875))) (node (node (lf 1008894837821472912) (lf 1144031963700510806) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8707854107422429315212) (lf 1117019159478976612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999)) (lf 3391859))) (node (node (node (lf 1253511) (lf 819205) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 117661435084876) (lf 1450033) (lf 1450033)) (node (lf 14564384919) (lf 1022408385884373028) (lf 14564384919) (lf 14564384919)) (node (lf 7986798679) (lf 104463939911706) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 131950455947348) (lf 11879456909) (lf 11879456909)) (node (lf 17114325179) (lf 126450682986550) (lf 17114325179) (lf 17114325179)) (node (lf 2089119) (lf 6789068428839538032652) (lf 2089119) (lf 2089119)) (node (lf 3326217) (lf 96768163708966) (lf 3326217) (lf 3326217))) (node (node (lf 10671579275) (lf 117658348077110) (lf 10671579275) (lf 10671579275)) (node (lf 7047159881) (lf 9150621000632472748108) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 6125012664882062114830) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 7674728344649111994430) (lf 3490125) (lf 3490125))) (node (node (lf 127005338427555) (lf 1135039058096914544) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040714439) (lf 1022420478901846028) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 8117396136133673811988) (lf 16040911055) (lf 16040911055)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 113260301500421) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 1116988373153005614) (lf 15637749927) (lf 15637749927)) (node (lf 123709085573265) (lf 1022405086275698708) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587504) (lf 84672461881366) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403029131) (lf 5637586949) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 15435874388) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 1022435874480783408) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 7969822190140798730272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 131948912345095) (lf 1220629) (lf 1220629)) (node (lf 104466222612640) (lf 8265060181606887161914) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101206689) (lf 8117288045344570212364) (lf 15101206689) (lf 15101206689)) (node (lf 3195173) (lf 120957419880486) (lf 3195173) (lf 3195173))) (node (node (lf 6241624097) (lf 112160790052940) (lf 6241624097) (lf 6241624097)) (node (lf 1663115) (lf 1080987063388209236) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 7010609502809062080526) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 120959433146436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 139648581017726) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 9150666020136072118318) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761491) (lf 1022418280549646358) (lf 1761491) (lf 1761491)) (node (lf 2023669) (lf 7969885235038023893014) (lf 2023669) (lf 2023669))) (node (node (lf 9961448974183116652550) (lf 1116994971095728186) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 94905178124557991190806554) (lf 138553498501216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 120960373571738) (lf 15235317828) (lf 120960373571738) (lf 120960373571738)) (node (lf 14020088509751603462204) (lf 118757993938976) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 963857191810515078) (lf 918829992099020846) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 918844288368394372) (lf 1080966172667314234) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 8117414146134136815628) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7010609525898806263864) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 10604019796) (lf 12819095707) (lf 12819095707)) (node (lf 114912724033677) (lf 9371954913417183887446) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 6493947549655459119124) (lf 7584194637) (lf 7584194637)) (lf 3391851))) (node (node (node (lf 1237127) (lf 13691314252) (lf 1237127) (lf 1237127)) (node (lf 97318524510375) (lf 113262180548666) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726246480931749908) (lf 1022407286104293408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 7969786158045244817434) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957263) (lf 1117005966212005966) (lf 5435957263) (lf 5435957263)) (node (lf 8389107771) (lf 1008908577555300406) (lf 8389107771) (lf 8389107771)) (node (lf 138553499295948) (lf 14764761180) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204243271870) (lf 7231979450987862016036) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805780629) (lf 14362591318) (lf 10805780629) (lf 10805780629)) (node (lf 8486466157489772093574) (lf 8265105227498765598796) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498665) (lf 120955675049996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 7969876248729490063420) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1135030262003892320) (lf 12013854883) (lf 12013854883)) (node (lf 61028331806791) (lf 9372026979807314968678) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210991) (lf 6936714443421567451156) (lf 7584210991) (lf 7584210991)) (lf 3252619))) (node (node (node (lf 1253509) (lf 15436128358) (lf 1253509) (lf 1253509)) (node (lf 11216124826914795094032) (lf 131955086458956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430036119) (lf 1044959919126413348) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 8117504225823265783834) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1008923973335646294) (lf 14027202705) (lf 14027202705)) (node (lf 105015911243935) (lf 1035945568885194806) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114456223) (lf 7674512144379207122956) (lf 17114456223) (lf 17114456223)) (node (lf 3293455) (lf 7969822193439333613606) (lf 3293455) (lf 3293455))) (node (node (lf 837756402512576650) (lf 136350046027830) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15638012103) (lf 1080977167783460942) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 84671925010446) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260753) (lf 7969885257028256448574) (lf 3260753) (lf 3260753))) (node (node (lf 1035923583082487942) (lf 1144052854421438588) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 1022435872064864268) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 8117414150532183326740) (lf 16040714415) (lf 16040714415)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 10604306516) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 8265069182209072152622) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353741) (lf 855765299705135124) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085497268139327664) (lf 7674593214670058078230) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476787339) (lf 123154362794038) (lf 11476787339) (lf 11476787339)) (node (lf 1405154423445192728) (lf 17046683732) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 136904298930329) (lf 1022435875017654328) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 103364830920736) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 83572884127876) (lf 1080990361923141637) (lf 83572884127876) (lf 83572884127876)) (node (lf 1597507) (lf 7896134307331279798330) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 7010510422517748121612) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 101166881374256) (lf 3260711) (lf 3260711))) (node (node (lf 6241624077) (lf 1144026466142371916) (lf 6241624077) (lf 6241624077)) (node (lf 51132727140365) (lf 131948912345172) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 104463134605326) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 118760544075846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 95663149137925) (lf 172037) (lf 172037)) (node (lf 3288637453) (lf 13690830902) (lf 3288637453) (lf 3288637453)) (node (lf 48933972369477) (lf 1044959918186889238) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 120956346138646) (lf 2023651) (lf 2023651))) (node (node (lf 96217938927759) (lf 963882476215304197) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916399648939) (lf 16643981412) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 1044959921408114758) (lf 6510321749) (lf 6510321749)) (node (lf 139104597409980) (lf 7010510435711887654948) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 3825410071) (lf 1008901984646594606) (lf 3825410071) (lf 3825410071)) (node (lf 1630279) (lf 9372026955618059157562) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 7969849200743446724620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 114361557975096) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 138549069316180) (lf 1318945) (lf 1318945)) (node (lf 130306960629957) (lf 1035951066443448416) (lf 130306960629957) (lf 130306960629957)) (node (lf 893029) (lf 7674539170375017906196) (lf 893029) (lf 893029)) (lf 3375473))) (node (node (node (lf 204805) (lf 688133) (lf 204805) (lf 204805)) (node (lf 131403519221903) (lf 12483067962) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 1022420480244023328) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 8117396139432208695322) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 117656804573268) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 1008918473160097846) (lf 1564735) (lf 1564735)) (node (lf 1843359) (lf 6493893502061884063756) (lf 1843359) (lf 1843359)) (node (lf 3482023) (lf 108862657576996) (lf 3482023) (lf 3482023))) (node (node (lf 14563942553) (lf 16107421808) (lf 14563942553) (lf 14563942553)) (node (lf 5436416071) (lf 1008918473428697164) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 7969660050658608447502) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 8117459208518689669180) (lf 3342661) (lf 3342661))) (node (node (lf 92370051022980) (lf 136350046027876) (lf 92370051022980) (lf 92370051022980)) (node (lf 12322920481182758551566) (lf 1022395190134030348) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 90169885884436) (lf 8523735119) (lf 8523735119)) (lf 3449251))) (node (node (node (lf 1384593) (lf 16643981317) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 13825114190) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348821) (lf 1022424878693253158) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 127553684439066) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 1080981567373705302) (lf 1812111379) (lf 1812111379)) (node (lf 12819341497) (lf 1080987063388209206) (lf 12819341497) (lf 12819341497)) (node (lf 53332555800609) (lf 82472767504396) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227927) (lf 103365233573926) (lf 3227927) (lf 3227927))) (node (node (lf 6241394715) (lf 927843788423544890) (lf 6241394715) (lf 6241394715)) (node (lf 14564335817) (lf 9298122896727891165262) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110232232) (lf 7969714093854136991758) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473749) (lf 8560226103384309628990) (lf 3473749) (lf 3473749))) (node (node (lf 3288670247) (lf 113261375242286) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1022398488803180558) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 7969849205141493235732) (lf 62129454063665) (lf 62129454063665)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 10604019717) (lf 1138823) (lf 1138823)) (node (lf 385067) (lf 1144009971320127534) (lf 385067) (lf 385067)) (node (lf 132506252353681) (lf 1022438071625023508) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 7674674279463350894614) (lf 958515) (lf 958515))) (node (node (lf 7453250302387237781643) (lf 131948911968261) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622809) (lf 131955757547606) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 990895278759051324) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1040507) (lf 104464342564896) (lf 1040507) (lf 1040507))) (node (node (lf 10256632912558071889926) (lf 1117019160485757030) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624729795) (lf 1008908577555513402) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 7969786150348663422988) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 104465416306736) (lf 3440941) (lf 3440941))) (node (node (lf 88521357615247) (lf 113260301680718) (lf 88521357615247) (lf 88521357615247)) (node (lf 100344827885064449117683724) (lf 1117024657037197396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 118756785979406) (lf 1958059) (lf 1958059)) (node (lf 3457381) (lf 127557308317776) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1220741) (lf 1080959575597105157) (lf 1220741) (lf 1220741)) (node (lf 11068532865973654683660) (lf 15033172022) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 51133264076821) (lf 1022418280818081818) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 7010483408616565243930) (lf 1859763) (lf 1859763))) (node (node (lf 7600770206283894702214) (lf 1035940071326973957) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855787295844221098) (lf 136354877866086) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 68725718556749) (lf 1044959922079203408) (lf 68725718556749) (lf 68725718556749)) (node (lf 2089087) (lf 8117360116132747804708) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 1116988375703683118) (lf 5972893717) (lf 5972893717)) (node (lf 98531217821732469624815622) (lf 9371873843126332932172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 7674728317161321299980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 7231979464182001549372) (lf 3359035) (lf 3359035))) (node (node (lf 10805829777) (lf 1035945572643422294) (lf 10805829777) (lf 10805829777)) (node (lf 8707854109071898132676) (lf 9371981940512506298464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 6493974571253223391252) (lf 16980517101) (lf 16980517101)) (lf 3482023))) (node (node (node (lf 598033) (lf 14362001415) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 138550948364346) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419007622332438) (lf 1022435873407041568) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147447) (lf 8560136011600552755226) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715087) (lf 126450682986501) (lf 10805715087) (lf 10805715087)) (node (lf 69823216672815) (lf 113256409186358) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089175) (lf 78074720927756) (lf 2089175) (lf 2089175)) (node (lf 3211529) (lf 127554355527716) (lf 3211529) (lf 3211529))) (node (node (lf 1270046982567772170) (lf 102265185058870) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5973286981) (lf 1080976068271964236) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 6124994650483552600078) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 8117540273311982485564) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 1117019162029260902) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 1022405085738827788) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734831) (lf 7969786154746709934100) (lf 17114734831) (lf 17114734831)) (lf 3391869))) (node (node (node (lf 1646761) (lf 16912523388) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 126457662455886) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 1044959919260631078) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164280) (lf 6789149504627947126816) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013707411) (lf 1035951068658057312) (lf 12013707411) (lf 12013707411)) (node (lf 12819308705) (lf 136347495727158) (lf 12819308705) (lf 12819308705)) (node (lf 1585320401323098144) (lf 7969687071156861091852) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162395) (lf 8117423167627042734118) (lf 3162395) (lf 3162395))) (node (node (lf 4093861901) (lf 1080966175754420282) (lf 4093861901) (lf 4093861901)) (node (lf 5167996995) (lf 9298167932724164952142) (lf 5167996995) (lf 5167996995)) (node (lf 909421) (lf 90169483231246) (lf 909421) (lf 909421)) (node (lf 3473751) (lf 118760007204926) (lf 3473751) (lf 3473751))) (node (node (lf 3825541157) (lf 126455514972206) (lf 3825541157) (lf 3825541157)) (node (lf 101553310987325458780586000) (lf 1022408384407977998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074449) (lf 8117450179329202356244) (lf 132507192074449) (lf 132507192074449)) (lf 131950455947269))))) (node (node (node (node (node (lf 90119) (lf 10604306486) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 95663149203502) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573321) (lf 1044959917650018318) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 118757188632596) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812062219) (lf 17046757502) (lf 1812062219) (lf 1812062219)) (node (lf 31339772796951) (lf 14362001492) (lf 31339772796951) (lf 31339772796951)) (node (lf 103972048106303450790821912) (lf 1022424879364341808) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641238745) (lf 7969786161343779700768) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 126452763508836) (lf 12013756563) (lf 12013756563)) (node (lf 12416589985) (lf 1144050653250650166) (lf 12416589985) (lf 12416589985)) (node (lf 15101304993) (lf 6936696424625011425292) (lf 15101304993) (lf 15101304993)) (node (lf 3244321) (lf 108862791794726) (lf 3244321) (lf 3244321))) (node (node (lf 6241394709) (lf 112160789921868) (lf 6241394709) (lf 6241394709)) (node (lf 13758980235) (lf 1080981565829988436) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 7969786151448175050766) (lf 909387) (lf 909387)) (node (lf 3277145) (lf 108864805060676) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 136350046134392) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 1144009971320258606) (lf 11745452171) (lf 11745452171)) (node (lf 8855446076609772716176) (lf 1022407285433204758) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 7674701301061115166742) (lf 811059) (lf 811059))) (node (node (lf 112159649513604) (lf 963872583764852794) (lf 112159649513604) (lf 112159649513604)) (node (lf 94905178124558541550665770) (lf 126458870415456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810587) (lf 12751495230) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 7969930276531855818784) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 711652314142883974) (lf 11678236718) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97926090784102505085681668) (lf 8855446063959214129210) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 101164465455116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 118759067680816) (lf 3440943) (lf 3440943))) (node (node (lf 12819112095) (lf 1144027565653999694) (lf 12819112095) (lf 12819112095)) (node (lf 112713566560397) (lf 8486511197877514797142) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7969669061156398088212) (lf 1941613) (lf 1941613)) (lf 3457383))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 16912449590) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762089264516544363790356) (lf 1022438072027676698) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131109) (lf 7010510430214329516058) (lf 8121131109) (lf 8121131109))) (node (node (lf 1140973581) (lf 1008919575289135182) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 14496325720) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 8560118002699601379364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 13691502668) (lf 10805780631) (lf 10805780631)) (node (lf 7896134315035445444742) (lf 1080976068271833164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 8117504218126684389388) (lf 1908841) (lf 1908841)) (node (lf 3277119) (lf 8560145037491505184828) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 123155906330720) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898083468) (lf 1144040757645852772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 7969714097152671875092) (lf 7584211047) (lf 7584211047)) (lf 3424627))) (node (node (node (lf 1384583) (lf 1089636) (lf 1384583) (lf 1384583)) (node (lf 7583703087) (lf 123158993305676) (lf 7583703087) (lf 7583703087)) (node (lf 14430134471) (lf 1022418281489170468) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 8117450182627737239578) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 136348368306260) (lf 14026940557) (lf 14026940557)) (node (lf 12819226783) (lf 131948912214070) (lf 12819226783) (lf 12819226783)) (node (lf 17114521807) (lf 6936642381429482881036) (lf 17114521807) (lf 17114521807)) (node (lf 3162383) (lf 7010591501604692099110) (lf 3162383) (lf 3162383))) (node (node (lf 12550660251) (lf 123155906297910) (lf 12550660251) (lf 12550660251)) (node (lf 13490512069) (lf 9150666036628746534988) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 7010456380421731205134) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408207) (lf 7969876249829001691198) (lf 3408207) (lf 3408207))) (node (node (lf 783718705347707014) (lf 1144046257351671920) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893165199) (lf 1022421578413490188) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 101165002326036) (lf 16040911023) (lf 16040911023)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 113260301967438) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 8264979110216524578862) (lf 11879653541) (lf 11879653541)) (node (lf 132505178595473) (lf 1022413882368851988) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 6789122477532624715798) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476770955) (lf 9060384822) (lf 11476770955) (lf 11476770955)) (node (lf 34638307581975) (lf 16107044948) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 1044959919931719728) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933528) (lf 101165807632416) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5704425491) (lf 131950455947364) (lf 5704425491) (lf 5704425491)) (node (lf 104466222547104) (lf 918836585276473402) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890961617) (lf 87970325725196) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 127554489745446) (lf 3309861) (lf 3309861))) (node (node (lf 4093812749) (lf 1080976071359070284) (lf 4093812749) (lf 4093812749)) (node (lf 1679437) (lf 1135030259721961556) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 8117414147233648443406) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440993) (lf 127556503011396) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 139648581034110) (lf 1597603) (lf 1597603)) (node (lf 3288686629) (lf 9372026949020989390894) (lf 3288686629) (lf 3288686629)) (node (lf 14430134419) (lf 1022425977131155478) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 108861718052886) (lf 2007267) (lf 2007267))) (node (node (lf 9961593089371192508422) (lf 1144016568860000314) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105016045559987) (lf 139653010145376) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 1022431477910601798) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 120957017227296) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253401) (lf 927837191353778222) (lf 1253401) (lf 1253401)) (node (lf 109964384813188) (lf 1144016568390025274) (lf 109964384813188) (lf 109964384813188)) (node (lf 57731273252903) (lf 8560136003903971360780) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 103366441533496) (lf 3260721) (lf 3260721))) (node (node (lf 10671546511) (lf 126454441230420) (lf 10671546511) (lf 10671546511)) (node (lf 130306960662733) (lf 1035945568885309526) (lf 130306960662733) (lf 130306960662733)) (node (lf 925805) (lf 6789095454835348815892) (lf 925805) (lf 925805)) (lf 3457387))) (node (node (node (lf 1368199) (lf 13825064965) (lf 1368199) (lf 1368199)) (node (lf 97318524510351) (lf 12482936890) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400518164) (lf 1022408385615937568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 8117360110635189665818) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214731789) (lf 1144027564110495822) (lf 2214731789) (lf 2214731789)) (node (lf 1024061) (lf 1116994970222805046) (lf 1024061) (lf 1024061)) (node (lf 1843415) (lf 15235514460) (lf 1843415) (lf 1843415)) (node (lf 3293443) (lf 7674701308757696561188) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 15033679968) (lf 12416393365) (lf 12416393365)) (node (lf 8486466157489704943750) (lf 8486466156383682871372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 127552744914956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178821) (lf 8117450201319434911804) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 1144037461258649696) (lf 12013887651) (lf 12013887651)) (node (lf 44535523106831) (lf 9372063008604333998182) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 7010501419716539875348) (lf 8523735143) (lf 8523735143)) (lf 3375481))) (node (node (node (lf 1384581) (lf 15436144742) (lf 1384581) (lf 1384581)) (node (lf 11879702697) (lf 136353133035596) (lf 11879702697) (lf 11879702697)) (node (lf 16577650839) (lf 15235055652) (lf 16577650839) (lf 16577650839)) (node (lf 16712130775) (lf 114359544709146) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252850316) (lf 117656804687958) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 140200551866543) (lf 1117010363385823286) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465017401502) (lf 8117234002149041668108) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3277077) (lf 8560118003799113007142) (lf 3277077) (lf 3277077))) (node (node (lf 2214813717) (lf 138549069316150) (lf 2214813717) (lf 2214813717)) (node (lf 14027399365) (lf 8265105228598277226574) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 6125039686479826386958) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342673) (lf 8117459209618201296958) (lf 3342673) (lf 3342673))) (node (node (lf 1035923583015338118) (lf 11677384750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412365) (lf 1022438071088152588) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762097385646) (lf 8560136008302017871892) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 117658348077061) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 95664223191086) (lf 15637815465) (lf 15637815465)) (node (lf 123709085556881) (lf 1022425976996937748) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 8560036930209727168534) (lf 974965) (lf 974965))) (node (node (lf 13624270987) (lf 9060515894) (lf 13624270987) (lf 13624270987)) (node (lf 11511308765289750265880) (lf 123159664394326) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454570696) (lf 1044959920468590648) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531562716496056) (lf 7231979448788838760480) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10000416900) (lf 1080990363466727526) (lf 10000416900) (lf 10000416900)) (node (lf 4765294659) (lf 8265069188806141919290) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 7969741114352389636108) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 7010609521500759752752) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998019837231116) (lf 113260301549646) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 51132458639373) (lf 136347495727188) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 107761669537806) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 120959567364166) (lf 3375461) (lf 3375461)))) (node (node (node (lf 303109) (lf 963865983540641797) (lf 303109) (lf 303109)) (node (lf 4094042125) (lf 13825065014) (lf 4094042125) (lf 4094042125)) (node (lf 48933972369429) (lf 15234940950) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 127553416003606) (lf 2023635) (lf 2023635))) (node (node (lf 113811198713999) (lf 963882479503720524) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916399648923) (lf 16912449636) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057741) (lf 15235334214) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104597278908) (lf 91270471270436) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 5972893719) (lf 95668115636270) (lf 5972893719) (lf 5972893719)) (node (lf 56630687948871) (lf 9372062984415078187066) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 8117423153333391573004) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211577) (lf 118759604551736) (lf 3211577) (lf 3211577))) (node (node (lf 6509830169) (lf 139648580960340) (lf 6509830169) (lf 6509830169)) (node (lf 121509793800333) (lf 1135030259721994336) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 8117261028144852451348) (lf 8389501005) (lf 8389501005)) (lf 3408241))) (node (node (node (lf 335877) (lf 1089620) (lf 335877) (lf 335877)) (node (lf 105015105904807) (lf 126456320278586) (lf 105015105904807) (lf 105015105904807)) (node (lf 12618104419557713788998) (lf 1022424878290599968) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 101165404979226) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 123154228576340) (lf 5436088337) (lf 5436088337)) (node (lf 34638576148527) (lf 112156897542198) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101255887) (lf 7674485122781442850828) (lf 15101255887) (lf 15101255887)) (node (lf 3514795) (lf 114360215797796) (lf 3514795) (lf 3514795))) (node (node (lf 14564139161) (lf 16644292728) (lf 14564139161) (lf 14564139161)) (node (lf 5973286983) (lf 9298167931624653324364) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 8117234003248553295886) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 108864268189756) (lf 3162439) (lf 3162439))) (node (node (lf 92370051022980) (lf 138549069316196) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027448523) (lf 1022398488668962828) (lf 14027448523) (lf 14027448523)) (node (lf 8523735087) (lf 6494001592850987663380) (lf 8523735087) (lf 8523735087)) (lf 3187075))) (node (node (node (lf 1646737) (lf 16644087928) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 117661569302606) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882133) (lf 1022425978204897318) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7010501426313609642016) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1117010364258517078) (lf 1812127763) (lf 1812127763)) (node (lf 12819341489) (lf 1135030259721961526) (lf 12819341489) (lf 12819341489)) (node (lf 53332555735073) (lf 5903651734897633214476) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277079) (lf 7231979452087373643814) (lf 3277079) (lf 3277079))) (node (node (lf 1812111373) (lf 102265185271866) (lf 1812111373) (lf 1812111373)) (node (lf 15638077641) (lf 9371909873022863589454) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129196200) (lf 87970459942926) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490133) (lf 114361960628286) (lf 3490133) (lf 3490133))) (node (node (lf 3825541159) (lf 11677630510) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412305) (lf 1022399588314824718) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 8117423157731438084116) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666571689989)))) (node (node (node (node (lf 1204359) (lf 10604306532) (lf 1204359) (lf 1204359)) (node (lf 483371) (lf 8855446057362144362542) (lf 483371) (lf 483371)) (node (lf 8855446076609906966728) (lf 1044959918052671508) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974947) (lf 101165136543766) (lf 974947) (lf 974947))) (node (node (lf 5167521805) (lf 136348368306230) (lf 5167521805) (lf 5167521805)) (node (lf 136351858360472) (lf 136353804124246) (lf 136351858360472) (lf 136351858360472)) (node (lf 9150593986187843141784) (lf 1022438074309378108) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007675) (lf 107762877497376) (lf 1007675) (lf 1007675))) (node (node (lf 10256777027746147745798) (lf 1135033558256893957) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8338874188302428700867) (lf 1080966172667183162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 8117360102938608271372) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 1035941174596911182) (lf 10805829787) (lf 10805829787)) (node (lf 100344827939109294114947084) (lf 1135039055815114836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 120955809267726) (lf 1859787) (lf 1859787)) (node (lf 3506533) (lf 120960775323736) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1351813) (lf 1144009971924451374) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 819254) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 1022420479841370138) (lf 64327403610181) (lf 64327403610181)) (node (lf 1728691) (lf 7674566195271317061658) (lf 1728691) (lf 1728691))) (node (node (lf 7600842263877932630150) (lf 1035940073541779532) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855787295844221082) (lf 139653412798566) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 13959454800) (lf 6241820749) (lf 6241820749)) (node (lf 1720444884832141422) (lf 8560081973902582349860) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825475609) (lf 1135002774213197870) (lf 3825475609) (lf 3825475609)) (node (lf 127008023060679) (lf 963882476215369804) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 8117450174931155845132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 7305766440476973973564) (lf 3391803) (lf 3391803))) (node (node (lf 15100813471) (lf 1080981568917209174) (lf 15100813471) (lf 15100813471)) (node (lf 8117504253868195217548) (lf 9298240000213807661152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 6789122476433113088020) (lf 16175177933) (lf 16175177933)) (lf 3506545))) (node (node (node (lf 79791760605869320014184452) (lf 15033171973) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 139650460008506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384979) (lf 1022438072430329888) (lf 14564384979) (lf 14564384979)) (node (lf 8523800679) (lf 103364428267546) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 126452763508820) (lf 11879456911) (lf 11879456911)) (node (lf 1432179320012849198) (lf 1080977167783411766) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1761439) (lf 5682263784414951669772) (lf 1761439) (lf 1761439)) (node (lf 3227913) (lf 6789194543922755797030) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 112160789856310) (lf 102815008776339) (lf 102815008776339)) (node (lf 7047028805) (lf 1117004865827799116) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 6936651389728249266190) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375437) (lf 118759872987196) (lf 3375437) (lf 3375437))) (node (node (lf 56628540203047) (lf 1135033560538775654) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040730831) (lf 1022407284762116108) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 8117360107336654782484) (lf 16175194319) (lf 16175194319)) (lf 3416479))) (node (node (node (lf 7379454317793767374980) (lf 16912539772) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 131955220676686) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 15235072038) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466033208) (lf 7010510433512864399392) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161191059) (lf 1135030260326170720) (lf 14161191059) (lf 14161191059)) (node (lf 12819243169) (lf 1117019159478976566) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401323032608) (lf 8117261023746805940236) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195163) (lf 8560145025396877279270) (lf 3195163) (lf 3195163))) (node (node (lf 6241345549) (lf 1116994972773449786) (lf 6241345549) (lf 6241345549)) (node (lf 5167996939) (lf 9371954909019137376334) (lf 5167996939) (lf 5167996939)) (node (lf 893027) (lf 7010510423617259749390) (lf 893027) (lf 893027)) (node (lf 3490135) (lf 120959030493246) (lf 3490135) (lf 3490135))) (node (node (lf 7046766629) (lf 131953073193006) (lf 7046766629) (lf 7046766629)) (node (lf 101553901283135817486237712) (lf 1022413881966198798) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 107762072190996) (lf 132507192074417) (lf 132507192074417)) (lf 95668115922990))))))
set_option maxRecDepth 524288 in
private def p26761 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c16c87928dab4164366439d8faa1dea0eec39d03ba296a1cec6d5158e1704537839d06f62a042718956873b1b54563821f156a14642e08a6f0b7a2b0434f85a71f562a042e583f10b1e1eac3f587970ebe1ed42fd8a910c9e0c94295823507393eae36a8ac7043e2ad428c85bd15821a7c2d384e1159217242c78fab2041404e2e583f10b1e1d9c1e9500781da01fa802c74d0e891b663de87a68dab1b543f587db2026401236ac6d90daa2b22522c69f05b2401a36ac6d5043e0b2c39e869f054e09f452250658a321e5c3af852b04720e8a831c7e90e7a1b0634e86c10c460a9a804cfcd0fb5401634f85a705961aa2500c7df0f1921e619b8cb683bb077456486d989ca255a25bc51b2011077680288790b4e16540ee8ac7096e2804112869d05c2413c16282c70c7e418c3f486d90fb612b425786a8a0c712dc5008a450cc621e42c8902120ae17545608a8112ae09cc80750518cbe173c35f503781be02f243cc1dd158e12dc500822520c621e482890370a3a18f455a8abd058a192c2d882d5208d40de81b9062a0a312bc81b90418b3e18ec256503783ba2b1c25b8a01044a40dc81087e90db241042d585b7158229bc2f08ff0a06f17142ea90370b49410616381dd158e1a743ed90510d49400e19b853090f321e40ee9013158d21e68019063058e077456384b71402089434e887910ee12ac0b58169099e40cc54f85a50cc2178456085ab2082415a801d063058e077456384b71402089434e887910ee2aac80184ab02d605a481985a50b8a179c55e865f0935418e80284b7209e28020eec4b71402089417082d105820af4319906115820774831859104c606ac4ab506385a212dc500822505c23f167e282bca0c316f435a500b897216ec0508fca9b6705d40c38db29f83028419283a08e4b0e041de44b7896e255a363c3ed0a8e182a25bc7250bae1a7443c8877148a198c36387e90db21e2c3ed84b709aa2aac27184df02ce2a0454f900b158e0b443d684c915223f04537500b8d3a2a4432685b90d451eb62b982c31f4609fc80544b7896e1eb237ec7d70df9417e370805e896f0b8c257887910ee059c2b982c5058218fc16884ad096e2b1a2b9c5a3045208ac2b947398f9a1ce23d6c4d515551d9e3d687df0ecd1cee3c4873aa0bb1b6438c505b8b7e182a82cc6390579415e2e486bea0ab054c14f50538bc218423d7c7af0b1d41463268a908da31b443ee504f844a0b84160504d844a1692362c69d0d89412e03b807b03891e4e33186c28daf1b5c3c944b7896e0e145375025820204b280fc5c9203d126e2dc9024892f125c03d849aa093175c34e866305ba1b02823c69d0d4641161e890438d3a197c2e786c08a6b146c29a46ad8b6e1934356504187a21aa281fc2ef0d9940f628e852103d140ee36c87ab0b1d40e6139830ea06f0e24540500b85020e348055031813605a4805c38b00613ff61c38383006107760ee9031044a28042e4869d0e4a1b147fe900aa06b40343f75031a062255a819c51f0a4200c2818c5af0b921a740b384df153e40b43f486d90fb6135455582e305820b1c1688ac709761aa2817c2e3058940b633086bea0571f8c3b1c7bd0ec540a60b382c0a04f132c2e086b8873f16bc1f8837b01420e7a812c6a90fb6408e36c87e90d7d4086522901f8cc61afa80ec5f920371f743ef87b6a0333e943da50178b92405634e86c0a027130454850119d3a37ec0c18d3aa01f02e411282ed04bd1cfe13385fa8e4b0b7452246d585b229121e8d0010fd1092e28d873f0e861b4436a87250f461ebc125853507a2163a393c727201b1f543d2500b843a099c1244fa99f52163a804c3370a691df63d387bd0ef9401e13e82a6a00b059c4ab42ad844209f415646bf8d3a1afa801c4b3152140063f587da9fff1ef43944ffd8e521ef43f84ffb83ce179c0f546e18f661b820eac03f040e07527fcc0ff01fa1902051c5e10152028c2df8091044e169208cc03d02313a9e22f84630c813a8e7508ea306aa3a9a750c35706c23a827f7c53d06da3fba0eac1c903a90c76028831d07020d1a7fbc5bf0ae93fbe0278fee9feb013c105807e9fe7080414a42bb82da0aec25585a4822703ec0a781129fe30e142d24fef83d600bc1a5446788d6119c3204fed86d20f6c2124feb9d6217d47554fe98a3a19c43204fe781f6044a7f2c2b302d93f8e01d80a28e1b1f643864fe1809e07ac00c807e800f013c10481ec80030034003800100be0ce436d87578fae1d5a7efc66b1fb53f76208807e9fb717ac17486cc9fb30a6c14e807e8b170ddc03f457f8afe1aac3ed86d90e7a1f0c153858b0c5515fe2bf85830c560a9c7ebc7c70faa1d027eac0f9022d1b4e25f83250c9e028428c852b0f361b4c7e9c71d0ec208f42c683a09fa301cc24c4fcf8eca163c36b87b082cb10ac23a845682c305840b280309f9b1fac39e44239f6613ea20fc41f00ee108a7e5c3ef06f60e7a7e4c2c1057e3f1e2cb8fc58c661ad27e1c3ef09fd08f62dd823c9f830fbc7dfc47509f53ef637a87cd0dd13eee1c284ac9f7317041c286bb1f6f18c42564fb586e21a3a7d9cfa50f153ec63f68faf8fbe1cfa11ec0a104793eb61f784fa9f571fb47d4c7df0f593e9e18c8367065d3e963f587e89f4712b431f82c28ae712b42188433006115c62b8807d0ae5) (q (ReplayFast.packedGroup 6 0x19ea7d4c3250a491fae2d886aa8fbf11ec33d47d9841e075a3ebc0df01811f5610e87ae8fa70c641a547cd9f521e8a3e5c4770cf50aee0d682ba8f93012484146ed81961bb23e1c5b520c91ef61bd901289371a6c24d457f8d3615fa04bc04b012d1df628d877c814700ec05146d38cca400a299c5bb0da510be28d8532824b049421747bb830e424a3d9c185212d1ec6022907a8f4319bc83142ad85ae0ab23c9c69d0f251e660468fe48a4b146429245318a3614c20e9c03703a50ca601c8328864f00e4193432b80720caa090c0450241047e022811e82470114091411d808a0472088c035022102b602180ac8163010c05840b3808602ca0f1c04703c5078602381e08677012419d433d80920cf219cc04906711b0e34e86c28e371f7c38d47958fbe1e62371c7eb0dc51db63f587a08ea71ecc3a947158f661c52397c7b30e5d1bae3d986ea8eb71ecc3b6474d8f661d6a389c7cd0e251bd63e686f48e471d34391477f8f2a1dfa3bbc7950eed1d963ca87648e071e5438147af8f7a1eba3d4c7bd0f751e6e3ea87d28ee71f543b947558faa1e6a3a5c74b0ea91dbe3a5876e8ebb1d2c3ae47898f121ea23a4c7890e911cc63c487308e2f1e2438b470f8f121c3a3a8c7d90ea11bfe3ec86fe8e231f5c388462b8f9618aa372c7c90c551b8e3e1862a8b1f1ec42c7405f8dca017a36ec6e300bd1b6e36e805e8d9f1b6c02f40138d9e004a3a2c7450e9a43063fa9014854f1a7c15342a98d3e0aa2155c69f05551a8e34d86a28d571a6c35546a98d361aa2293c5190a4d14a628c85288a57146429550b3809642ca852c51f214941e60269078a06f012c81b50898a3a42223d3c5bf0f4d3fee0278ffaa17f03947f1500f8bda403a812c04d204940b62ea902c822700f40894fef841a3fba7f3c03d1fcd42f60468fe283cf013c0f341e9809e07a20f5c04f03d507be02781ee869701441a5434f80a20d3a1a4c05106910d1e0288346869b01441a641ed809e07b27dcc4c91f71029e01d80a683a314840e8431f8a3e0c7a08bc03d022d02fe02580be8187012c06145458a3a15127eac03d1fa904a60268128825b0134096412b809a04aa060c04b018102ee02580ba817b012c05e40a580760292054c03b0151045601e8114824f013409345438a3a150a2a0c51d0a8114fe28e853e83b700fc0ed41d7807e075a0ecc03f03b10cb6020832c86630104198432f80820cba199c04106650f6602583d8804300fc010503d809e40f27d3c0411f4d1d9e3b3858ea17708dc1198d12a1070d5484140978176025404b85a4a16f190408590b6a1733a547ad84f91ebd42de2d0859f013a40ca299c5cf0a650f6607083d9216542d631786350d1d42ce04b80bca163012c027825c87ab0dec1f783d4a15f36541218f009e073c0c7c750ad9ca205c469046999bce05bc72b46978d2e18b434c4d379a6e37dc0c18e98885f10bc83150a586d60dc418f507d892641f2849c16f030633fa831c49108e10086033802103ad34266848dc303223a62733c493094e145a6fec19f0a2d34fe25f83251bfa399c0bb8d3e8f4f177c20286108e53177c20786108813177c2b684090c150186038806f00d601b443e80610f4a158c39490ad0f4d28063a2874d21251f760d281c48f4f018443e886700d601bc03687a50ac601c43948fdf108a220c42082d90b72192c422821f110621b42e7905c8e5309cc2f0822505c23f8412d47278a36174c33390ae80c321f439390ad00c2429c4188867108a220c2d8864b043a0b6c831424b94021f72030c87d0e4e42b434d8061003201bc16a884103ce42844188867108a21b428c85b1044209f415381df0cce174c3a1824b0f7a214439487a70bbe09248528532a15f077c29950ad85962112831c5d720bb1a6c831473da0ba1cf23f4c7eb0fd2410a393c06100de00640f390a12156429c420806100de00640f3803b007e010444186631062219c43685d7043a0b7428c81df1dee3ad468a8523046a14cc3938248a1570b8c40050a98c9616c4352c69b0d49428628e90a0a14f19ac84550a58a8e0994306471f8f7a1c7a851c17718711a9e34d86a6a143158c3369088a13f372c84ecd0f02ee390a205c5df0816184284dc5632133176c30650638d4a400680090629c77425c68381771c75425e0b7818319f53c0e781852f1f0d425634f822105ae0a9a849c7f5208542462ce8610a11f3ffc3a14fd79fae18aa846c1f318f9422e2ee86cc9dd3177417586cc9d6700fc0208eb31dde148c77450898bb61502843c4b11f7d1e962f082730c191da63d287d50ed13dae7b585231da51e763de879c815f010c0575085880206e43b687b30e111b7e3e686df00bd420e2009069a0d2017a840c79b0faa1f82838d07320e21a4a83fc7810de71f5c379507d892a01fa838c15320e11f163ef87c50c55122e1ae848a8ddb09b405687310f121bb283dc0f3023d41e60a58126a0ef107403f507584fa291a399c7d50e651f1e3ea87c70c551e163e687848dcf1f5c373477d8cca115c3be8530a0e70554838c0e900fd41be075807ea0db0b54188506b8ee21122370c05f0dc21e1a834c6df0f9a1daa833c3010c1941660258262a07f038403f502182ae01fa7fec27704ea01fa7d5c5e104bd2b1e140827f1ff9296e2f5903e8f5719c42f186cc8ef7) (ReplayFast.packedGroup 6 0x90c3764c578a46315a92fc133023d497631a863b0a3a147c23883db0691496e6688cc90cf2326292cc21303ad43262d983252191495e65684411991495628f832ea4a7147428f8461069549466648cc109f2318a927c3ab06de0cb2926c54919a1492e1468c24a47b00f491e5249829e0462923c51d00d2019c2ba4c1da48e2fbc0c18c1ca48f061c0c58bd6a47f332c0ba923ea48b07ac12d51c381ce470a918c6df2461490e0738420a4830dac34742118422075a91fcc491996061c0c58c1f17e248f607d808d206548ee28e923980f601e42ba523786ee182491ac0ed084948ce2e48657202921a602288691ac51b8637084849afb16442cb825e90d301246cc846d10d11d4e3a9878690d301246cc80471b063fbc6d08fa71b2e07546be852310d148c638381b8a45f082c0f5414581f20514094522d8c9627ea915c27f04520af287ec54521fa14fa914c16b2279489e0a88fe6a3c3191c8f0522581d603b4187513381d644ca911c5bf0832038c1e150f581ba43d2910c6070c02169290fc613060e1a5a90ecfd900fe15bc34b521b8cc6405290cc21103b5485e2ed85630c1547fe2ee91fea42b16e4909d1110d7d18567fe86138c2a164430952118b7e105430546d38a361b4a907c65120c1483631f84a3095215cc162520b8d4643c433d52098056079a903c651218548162aa867aa407059c15f52018bd247fe17286cca3fb40542c482a6a3f719d429f51f98cf211128fbd03b0e3147d63d786e4a3e714941cc91f18eca1e7a7dac33306e63ed28f7c21303b547b61b98332a3d70cdc3be51e98eca1efa8f3c5c90b5a0fe42fb51e5843e0a9a8f1c7950f6d47862aa85248f833e9480a47238e461f028efc4bb059a1aa28eec5490a49476e0a88498a3b310b432051d785b2281a8eac4b30c9a1a8a87dc56b21f615128e9c56f00c201fa8e8c6870d0219028e7cff9239104160948103820a040c32051478116036c7f143c78aea451c2bd43bf878e16541df51cd87760ea42d251cb84fe08a416151c9829a04528e3c4c905a517f61bb84270c0617f42d246fb8eba1bea8d4c441062e0c9a385d1a90e1547160768426893f01cc24f51c38762109a8e0c0e7084946fe08e800f03c146f61b6834ca37716442cd83c2a373055424f51b780fa01d421251b58a920ca28d9c68d0af141e60809078a03b16ac80e51b186b21b7a8d7c3a5076616928d6c1fd006e011409a905ea35708641bc868d0af546a638881e2a34f041c32051a5842600ac0eb4207840e079a8d1c68d053d468604680a48163020c058519f8116036c05e46c19f4a3f34360519d8f5e1d0c3f886c0a33740547d8cfb1054d407680e86a2a333193425986a6a32f417c02f86f70eba04840088338a32b1b8c3e75193a1021492311c623054d3a1606580c91d09464604380aea31f035c0668d70a31b00d401c80371ba1462e1b08cbc996332c463c852f1989158636e87890ac146262dc864d0d491f4e1b387d2a30f1e6c3f75185865e0ef28c1c04100760f028c0cfb309fd45fe167917d8b721aa28bdc151023145e60aa849900ee07128bbc3d10d5145d607180a8a2e7037406051718bca16928b7c0db015145b62eb9014a2d7165c161516983fe417a52dc2ef044a296c31c82c4a2cf19143535165859e44aa8b1c2bf058218e42ce86cca2ab16cc8aa5161844a0b128afd05f0f0e121a5c3d15d170e11fc5d9515d88f611d45ce4b1b8b6e1aa2588cb1b07de2c428adc657229d45660398114a2af455c54743458bca19d41a2853ea2af193c559512b8c9a1a9a36ac2e505a244ac36a86b4a2ab0c94295515394da0fbc53f5151856e19028a7c6a307a21b0a8a6c6750c81452e0458030a29316e435151478cda15128a2d0cb04bd450e23b8458a28311dc222513f828a049a3eac5d90fa944f611582c0876b0ed42d2513b8c8a19345ce51398dc61f6a89bc07d00f2128289ac14b025544ce07183c0a2632b0c1668a58a25f082c0f6512d80ea01e40e246d58b22165c36a512b8c5a18cc366859d057944a60a981c500ea0a7a893c073084d44960a38126a2473ecc27e51218b9e447e167849aa0d30d8c10283ffa0d20ffa88ec7ed22371b4435151198b62192c3515117811e3f8a3c6c78d0f1644563688fa50d4615f435f4457866a115a889c4a30c8144461e886a4a21f179c29f510d892e3e62885c319068d419683287e4a21316cc23a864f085612c4192844507321d8c3ba51078996433a882c5e30ce20dac1bc853ea207178c33885450a7e08342bd510185d21eaa87fceab1d4a0f3c6bb50fd841a079a87dc1cd03cd43e6193874b00bd43de7568ea508aa384a87ac093017543ce328904706f21a4a878c6d10fa143be0808149024d43b60168348a1d7070c7ec50e9843215d233ec6470a9619f2873c2190af1439612f8261044607aa871c14f0229438611282bca1bf0a0c86ec02702d9436e7fc8114a1b33ac475686791d1d1cc636e873104d9435e2a58fa98b663ea286ace2908aa3df2869c3251f19434637986cea19f170435950cd812602f2865c27104de01fa864c525218f11143bb879ea18b16dc35150c38b82132435950978ce63f6a849c0e10181420e2e086b4a0f703ac0e250658dae13ea831c4b31f7d411e3288690a027085c2ba50038b72411a7f2c64908fe))) (q (q (ReplayFast.packedGroup 6 0x38e2674cd371a12061c0c58ce89b5b36b40ba8dbc9cab196c23b867e9bcb3a246ef816f1c9d34966f28e5502ee34921a1c051068600c29a7c20b03d14d3607390bca6971db43da4bc78a9e2f1a959c63f056e12b23bfc5af04751176334851b066e4acc315828f0efe11729a4c22505da0b127ffc08d014d1cd6110827d03be0a441248fff0e694d1e76982391a753f7613286128a4f16c4325852691c314744709032882f105c7ee53458b7a422c31686b4a68719ac36653418a961c9a8fbc267043a47dc11d5111a222405283bc41b20ed4cfe2a48726972715545c952b38a364aca8e9c56d23a544762d5911ca66716ac999400386ae000a96cc35d25b14ac61a992b0800b012400250fb8c7243ea3dec5ad0f791d163318744a66f01cc7f3475386ae1d4a3bec6570ef944fe07c913ea66b09f499b53058bc64cd290dc5c92435150e0a48542a0df013483752ed87624c12954c0cd25d9305606692a886770d7c19d43d7871630521d2c3a507ad4a860cf92a0a51b037c94651a986ae46a28d9c219236519f632c867ca6530db499452ad8a124ab28d1c21923454cf61b9832ca5af083496b52b58a2a4ad28f0c5a923c14a560d592948da7174436940b1818e02c28b2c4c122c93a160668e84a31f03648c7442f8cbe10ba092c66f02491ec609887b0855b1a7c1565263819609b4931872aa67705347f3528f81be4a3a434c04310d149be06d926ea6730dc492a510b86ce442a3a2c2d90e8a291299bc21f05b20a9a99ac67121f9447688e921aa667444490d533189921ae28cdc57d0b06466a997c3790941408610a90208ea704dc18b845506561d4c243532d81ce02a28cbc36907b60d322a1c29f0cde04a2090c6750a85000e0248455232e001400186f702414cae02281370dbd4ca629e8348a64f03841f0932583564332991c5ed07d54c860a186dea63f4b6c08a531d81ca42f298dc0e707624682881d1030ae14bc6011832e8b17054497881148137085c2c54099813602642d2531981da085c3048278a62f03ac21342078392081a98ac3e101c21082989c5df07024c462df85a4a0df051c83752d9a5b20c9a987c6732115093e127809781be025a1ccc37b0731406e80d85faa61b194488353098c6218dc34952dd86d20d2224fd19101ee4b72130c077093d0966130859d04b1077635b86b90ca207728e7c429239e4c244d5530b895a10b42775309a39e10a4983c4c113994c161d9808d20824aba981c5630d2d473e25a91cea3bb16a48ee530181ba43328e7c4bb239d3eae1398faaa5ef053408a8fe701fe12b28e7c42913693056014802d086224060b684ac91ff038c85e4429a60210a40df84c115111df632292128877130c2608b40885306fc0dd84af11fe2e3c48084bf16ae0e140d384df25f62eac31884290c6e18ec8e7819f09ca138c9068bc316fa2ca42ea843b08e6126497b836b06f216442df853f177e2edc3be8bba8877198457b869d04fa0b6480a87ef260630546fa843b0f8d4c0e0bd843d1cc14c0625d84b515254bfe7f183bea5fb18dc318868e8efb0cdc2a4877ca5f7067c25652f99f4a40b297bc49906ea0dc41de51a7a0be1e1c24441098212469a97ac35f20bd4bce01c835b20bd4bc600f801702a20dd403f52ef86d601fa976c08725514bae3378fd0a5d3068c0e252e787ce06948cf52e58eba017a93cc0e724f14b8e0aa84a0a5c3048496fc6fb06794b767de811ca5b700947f152d98ea612128d1c15723454b5e29e81eaa5ab0dcc19752d386da0d2a968c3b701494b3e0ab868d06f21272966c0e301494b2e0718fe2a5930c641b3832ca58f0dc424c52c586aa0ce2961c21900fd4b0609a8205023a0a5c95fc73b0df14af604180c7015d4aee1b58346905b20bc416807ea36301248d852b9802a007403f5079835241e295bc07300ee128295ac37501d610821ebc50d07ae490a959c7c50f4614d2958c049062e43e2957c08f01221692956c3750296119424c52ab848e02b2954c3cf015d0cee18b852f06754a9e01d80e300fd1d661a9831706720c9c3a88758a54b0c6c198424f849e09542d252a381ce0e9404880a4a543141c0e2529f8dba1cec14a43e387c642ca94ec34d069e01dc01480bea537054408a529987ce0d1a7e8c0771fa14a5e0f981c703a54a561f390cc800b1d3482f8005067148c606a9230a527109421092918b7e0f12947c095049e02fa2c5c0ed0b154a3612881e9004e02fa66fc08701591ece3d98cdf02e6339a5f2cbe5031205cc5ed528b88aa30d23cac7950f454a260499032a50f311427c8c42a50b03246025283981a04f462e4b938a9e2e4a93bc13101e604725b2c54916c9423628e8ab1156a153c5594c6da4ee42346365281828204e460d4c3f81b6022c05d4be5987e05c45f2527f8a421f6293ec151094149ee06c80cb18092af65608abca4f30ec4052527783fe07e46324c13982606140b98c0a9827304c0b78c3ea4eb033c06b8beaa4e70edc1985271803a018c052526f811602fa647d26f191e07d463e526f840607e4638525386d6494a936cc1b09f23062935cc5b02de310a5cdc60921d12e5e0a68118968b2e5c2a48b9a96872d245a2854b168549a608f907f0909499e07d8116958315245605265818e417a931c6e7015908462908210a4c3009405246ed808e) (ReplayFast.packedGroup 6 0x2722592d0c3155e18b484542a9947a294c16c8b25055227264e48677092e2a5c5538aa516de11dc2a591ed1ef50aa633b8b25092e294c16c827d0cae27242be869f070a132486193c90c620b1c256815b05521d048028ca50fea2e9c2e79014a183087c3a24f6783be1d043998290964b15f45298657164a0b644e48aa7154a299c2e790d70f821e5a592c42d05b209f42de83850992137c86193c909b612b431782c702b60f5c15493d9200a285486049c98f562abc51e91430bb614742be85bd13920e242d28b2514a60b642be85bd274a2dbe33b8497152e299c5528477064a3d9a592c4c90f4e4d5c13b91169393450c2be85bd14a62dbc33b89c904e6285413e86570c922a5c53c842b16492dbe33b9143092e294c16c827d0cae176c28e857d0d3e13247f893c904360b1c5228741200a32943fa93c716dd450e26f894e964b1a7c4fc8aa514ce08842da851906f647d24e4c5db0c1a18442b285671392108256dc02b02d9272603980eb053e0c423c9c075016a43922bec57d0f262b6c4e484e512cd272656d8b25139213944e649c989ca26e421589c90fc20e743cd8e550516450a4e4c649277911763d584e109ca27244dc899b0856174422e4adb964a19249e18af715d22be44b393bd0fb63e9481684e315b54f0e33b8b25092e1a7c324865d04fa0b645e18bad085611dc9dfccc7223b1f1c3f09188964b137459284df12cd2c9616c8b248f2744743c9505b880a416a88ec4e512f11e4e5948b2b0f262c848b28979218b1f6c7d2902d09c62c5a5d5d0c507a240b23c9c4df12f115f633b87930afa137424b93c309ba2eaa2bec7930afa4f9c5d5d11b17554116260911c8afb1e4c32493bf15ee2be426082cd0d4e41143ed857d1f4a48cc57a53bf8f264efc13e865d0c920b349de87db1f4a3f348fe8b24a08b2bdc57c8af3208a4ef29e0c2cd27824ef29dfc4df1399446e13e93e28afb19242be8af9277a195c3ed8fa5202a175426d8ada8afb192432e857d164b137c4e7457d84fa4f949d68b250afa1a8c3ed82cd277d2c9680a8b250fda160c88d53e58bb614747f8821b09822c942be914e964b0b343a247938c922ca42608793164a4fac59584dd27c94fae8018b288f272b343d58b2b27d61f6c7d28792a7d7459459453e984b2083487253e78cee4f9a88ec5c922394f9e24b93c2994b192465253c3a7862ba25d5c6771756125c9e153e58cee125c9e18b20a3c319242aa91e0a7c7087c165918920120a9a9f0c69f043e377e1bd8dde994b10ac23b8ca50f8d435e32490d6a7bf08340f653dd8cae415a2c7c5b50b1d4e1e324842b270d4f6e28e857119a14b3604692cca7b309cc2f087a50c224b5420c80a307894f5e2ef84051f4f4de47d383bc9fbb028419285b50f3a1d8c38f8fa907464d542a383ed1fb94f561f6905384e6414a9e9c16f1c0d4f4604c816ca0d7192421584770dc641aa2d4c5550b5217243f887a913f2099c2fc53cf8eb60ff29e6c5550a32195c34e86490fe21fbc3ce879b23c21f1a9e5c5a304bd4f262de86b888931dcc22453c78baa40522ecc5d906f640ea9dec4c127794f162dc877ca78711dc7be53c18fb64efe7d28fcd23f94d8e28d93628a6b173c29a4bb58aaa2ed29dec2cd0d4d46261659188a51b082494653bb81ba02f29dbd3b714cd4e8e25e90c4969b19dc24b84cd169a4e8c5ab53b99ebe3d8c33c8f2ea76f2aa41f88a78a76b029c7ff809109594ece9968e390c214ec63398640a74710ec9d153af8b7a1aca9d6c43b097e2d5a9d5c22d0b494ea631482a6a74f16f49d28f53064a2a929d2d1ed06660dbc30553a388ee3e7a9d0ce091f3e11047c6539f82ce4d22111d041044612b2224c17508914de6202937926ad28562eb8a14a73b17243be4a158baa28529cdc5e120994e667af8f53088237c29cbc5eb20994e560b5816920654e4e7578e09030635329c8c413065d10c615c85a4844710c421982230b49460e0388041007601ac9499182a6af16fc2029356a11319c4844538f880a0e041e0538d86de0cca9c5c18f19ed0d0e1a190fca713178c29f53878cb646543e54fcf86e20cca1cccfcf07314e163248325218e4d828f4d1e90bf54e0e1bd9364a6bb10ac9ae53818856450a9bfc38507854df633d84390a4947e67d4832523f14dee31d9312a6f3451c1f55377a55e029a9acc3c326b20f129b6c27d0c9a4db29bac365234d4db6215936ca6e7089417682c0a6e319b429f536f86f61eba9b6c6690afd478633d843523c111260b78448a6d7013c02885448e2b078438a86f6a6974d2c2fc526180e649829b4cff9022d088e113822300614d9e2da85248c5711143bb862aa6cb146c2e887aea6c7174481d47cb8c921f2a72ac6491ca945062159140a6c30c948f047cb8cb61f2a391c7230bf51d2603d80790af51c3e3a486f880271c3c009535f8bc619c42a0535d88ee11229adc029005a05b28a1c65b22854d66208832ea6af0e041e14e89864a3a227f8c5bf1fe14d5605085bb04754d4e1bd83a09c9f37b469681831d25377e2dd87ae9a3f063c0c88e928773377c72781771a3d0e9e1d383b90b494d463d485faa3c74abc0524e898b5215548f091e30bf138e607280a89bcb16442cd83bc9b5b0dc41974d099bca36b40c38d089b7b00b408b4d37a55e42fa684cdad02f6)) (q (ReplayFast.packedGroup 6 0xb5c804499985ce40e23c7c37508411de6338938888af10541e183bf23760e0c96a9210855b105430842a988ae0ab4154470b897e130453842ad8ef6115c15684d30d8f12fc53942ad88ae0aa4269845705524f9423b842b0c921dec32e827d0d3e2ae49d285190e160ab450244cb89a62dba154c4b50551115e3bc86a109964f64324865d0cee115c2ee93e70552125c23f8f9f099a16fc36393bc88af1de422b842b09964f6432493e7055211fc27284e1277a1f9436b84fb137e0fd44cc477988ae10ac9ec8aa10cee4f649f38497055211fc7cf84570856132c26487790bba16f453293b30142352a3bcc67727b24f9c24b82a908fe3e7c22b84cb099210ac5328a9d07f23e64270841e88af4f6432e867704fa115c9f382a9092e11fc66386490d3e447222bc45727b219dc9f382a9092e11fc663445789964f64324865d0cee09f434f87c50dc61f443b893e70552125c23f8fe5088a2a649df86490f8a1f447f2854708fe1de43e3878f08ae33342ee85bd26de182a666d3a723292a662a3865d04fa1a7c54c8ccd0a96148c54d90891db10ab616b82aca7cf134c265508983aa42229dfc4e512b1115e338845727114e9e2a7854b1565465655891951575333654e91951531132e265842b27c9132e9f584cb0c921dec32e827d0d3e4e9a265d3d90c92197433b827d0d3e4fac2658ccd092e4efa666c6490996197434f827d277a1f843e384c51999132e265877b1595132e9f593d90cee132c24b84c91f3d132e9f386490ef6197413e869f0e16409c26582c7199a1f1c3a0909514094fae23f847727d62dba9f3d3d90ef64f9c2158aa2a7d74f643bd84d513894f9e9f284770c921dec32e827d0d3e4e929f2d3d90ef62a8a22dc049008a116a9ecc4dd27b14f8e0398420a7b31dec9ebc4df12b50e661bd8398a7871ea42fbc5cb07ea17da9e0c5c70bed4eb616b8a048d8f11fc3f087e50f361b5c7f286c709f51d9e1bd8766a12b09f484a53a7957218ac53953a5958a2ae48cac519232a48129c3c221054d4e161fa85fa8ef72c943bd4ddf8baa377a9b7c3ed09f549a609b9268802700dc0099296a6bb16dc9b752058c8e481259cc3f507f22ce28fac3f914c11c2e20a91f483a7071c38581d2a683131c5445333a55e3f8a998d0431575416e2ef905aa3370fd427d47458b7a1e922d4c21f0e89117613e82d923361a9422e85a8a5cb47ec18947458b921d12962c5950b361832919c6750bce15028fdc07500e60a7a2b9c0790ae547d62df9052a3c31cf411d514d82fa343a835c4150c250cfe2b286750bb60cfc29f462b8a320c943154b6f855228f2553c7ed0da245923e1c5c1266115f63cd86490a3215f22d4d19b222111763ed85891f9a2912154c45d055216a41728aae8b53117415482d50b520bac1738b2b14462ee434f8519055a137c5d645a9855216a417984dd0f8614644e347c385520b5449a89790d3e0ab44dc45a988ba0aa417489ce8afb47843e3445da0d6117415482e105aa15f42de85a88afb15f422e82a905c20b542d4caa9154a16a491947958a3a2dba2bed06b08ba0b449e484c908ba0aa4170865d0afa45344fc457da0d6117416893c905520b843f8879d1f4a12bc32489f9154a299c19287951f522a9c2a385db0c164e9c1f687c288bb294c13e857d05520b5422e45858bce47ea2bec65d0552161417389f90afa45322c2d06b0b7a1af415482f30f4a151c34e865d05aa15f480a858523ea2a5c9c3827d12f147d615482d50cba40542ea84db14f115f63f68faf0afa294a835c2a920d60b8c4e6865d23ea45343f686d10c9213048a451f5a0d60aa417082e3126941ae8358aad0552197416a864923ea09f49e051f5941e13048a6911b8fda1b448a4506b85520b9c4e682a905aa446a156c22104fa1974324842b0f8e1d0415682a7030205e483550d788561f1a3cad3410f2a435a804c2a720121aaa8c1c595095944e62e49332a237446c4bc42a9855228f27e2c64926b90aa665282a8976f16ac35142a985522aba2b9c07304f10aa62b982a9176e3f1455489f90cba45342d48aa49f8b0aa41689384976f0b4491585bd1f8a0764115822513f20b747a48ed3268e08cc85f8f1c969b146489c91188ae72abc5a686490ae64b148fa82dd278515ce5578b4d0ae6137c5db4b4d85524e948c193ad099a253c26f939f169a4acc050838d014e35328c1c2a9274a1974324838525ca253c9cf92b309c612bc9e691830d7d4f362e485d516f54f0e556904515514e961549385a09e059c4a7535782a60712972c27325c92ede32e8649176e24d48a691838fda1b448a48aac976f130455645738cba0aa496284af275a47d49c285bf070a453495987f127ae4d5c36c918302ce2edc16284ad0bb615cc31b936aa58b19749625385870a0aa4257935702ce0afc31f84aca6af0e142df93d709dd4b962df8385044a1784858825b2736148428e863d03d60b140379394a58b27e48a687ed0da22ab488c8aa4976f47d42608bb726822eea8fac4c11441453616e916ca0070b748015143942a1afa7bdc42b08ee4e12154c2a9155e3296272894e96df10b48a642a9947a294c16c82a9155248cc592c7ed1f5e15f24e4d2e5258915f6164933488bb2aa455293cd24650aa651e8a5304fa19242be82a9164a1a7c557930f08ba) (ReplayFast.packedGroup 6 0x1474290821903d6292463f81df1409517628e8abea893086431a851d0c5e43a48389448a8b7515c34685a10c7a164c317925106061ad415e9459a896328aa2bc51d043215dc03d829ea8ab4ae47f150a3a146514e0c181711815514610c9370a89f085c80e544d8b32164c1808610a0cf16642c99066a8972b2c1658a5ea89316642c98610a80716c4a015257a4ae30820f4c20d03d1428e8518c0ca88f0de480e4c679902319c11a8be298eb1474290827504e607a2632c6350c5e1a4a62bcc650a4631d2626cc571899511628e8ab90a922afa643cc0f0882321aa21cc6f192208d45f95441841a40f2a19c51d179f01dc03a85749797147428f9432978f14745e385550a922f3a5e3c51d178e2f2aa1fc5f5192150f62cf85930a3e0dbca1dc3c3066150e6349837920254a260809288a81718d428e862f0ae20834349940986f215d29f2d2b727870dd421252efa5de2aaa9b8c37720394bbe5b78b90a27744ec721817f1a1d44ee0ba818b1a053de67bc8dcb031633ca7bcc1871ef140fe1ba903e8a6b414481a8534a2372dbc5554f798322343a7b4cdf71ef211047b450d19d5e3e7c27c8f9aa19f3c9476b82351a913a9e3458ea6a0bb2fcc610818318c52e765ce8d4ca04700f401d803f1baa344c0c18e78998f0d7c8684bd39d2a062c6984bd189ee13d47cc40bf817e06ca5d9c56d0ade01fa5ceceaf030605c47048fe71ce519663228658970b0194034849896cf352473781771c092cc62ea93e4945b16c4828854927861fc2404c809145a019403484df09312c0e32890ce945b135440449e38ac64dc2391c05125dd189e4b682dd12790a961528b310e46278c27284df17a62ecc2718661170a189c2ea82c705a2126c5e84627998e2d9c1528b3113c6059c2728bd30e463ee48278b0317a228b489d86268e471c8c25a8b9c998f1c8c4f184e509c6137c5e98b8517661754805866120461d7a152c2a509be278a152d05d17a61a7c39184f1176619845ce849722ba10ac88d8bd1227612cc66394091f3e1fbc3f684a70f8e1b4473882a52331446e5ce8bb30e46502c2648b6728121fcc36b90872235502e3918b9d096a2ecc8ae84f1092e3e7aa04d05d17a62ecc816911ba8122e1282ec4e513c533367a78ded08823d72391d40b155509262e982488c2f0b2c10f82db0bae185a313d11b2091189616c936c8c3f16b42e682670e464d522c7c7650b1d18661b4834a896f199425b457f8cce33321d1c6250c32187c313857e87370e8c2c0839aa03b14742bb4fb1840a407230ed0892102447230bd05d0c2e18747d84617a02a185c82e521b85b2486a9fbd0c3070a13247db51fd8b561a92847c66323f9163e28c869f043e163a124c2d7212a077c847824884ff086414f422984fe08a416244b78ba212da8eac5d524251c6e046803088b70d144b244599bd6110c7a6423b8e3608ea191c42b0cb611dc34d85b123aa12cc5a687e30fc21f943ce8773073a1e6c36b832327f2116c22c87cb1caa156c14393f69faf0aa44b745598a323f5a191c3230ab21492a1bc2cd097640223b3c54b0da50f5628c85b30ece0f523efc65b0fbd50d62ed90fca8670db41a447d58a321f52047c3850b7e18441e0808f217d50c62df8415283f0e14a0f5429a8523ea2a17c5a307794c060ce9300a85b15542e6826720392b663bd8ad8a857151ca115429a1024222570cb1d0ef62b82a13c0a11a99509623f8b6ea10b050406b90848fab16d43ea537d8b62195c2a590510fe21fbc3f6879d0f361b449be9118a847176c90854218ef625ba902c5c90bae286a8c3c65727ba461c90246c587a21b128eac5b123a9506e25e916528361f8aa0fc4c50779284628384ac941b283416c8a1084631d8c1bd82311bbd50762c68230a8370b3c7ee4b498982130c5a454198cc625b2311c6c50d86162431154178a8a15da7ebc3250b6612c47eb541589625042a09c5770c25504621584750889467634e85d506f646727ebc3ef0731291634e827d1fae2912a07c54913b950360508d42a81713544f1540989c6278aa03c5c90d8950162a486d2a0c70fd48ea824b20c5500e25e8fa921021aaaa00c27906214ffe331845ca7fb17847f853fb878213328c4c6050b4940062eb822105b60b348009188a7f300d401c844ea4070b8c90153f789fa13ec09f80d7253d43c68789088a73716fc9cd53f58bd61b329f9c7ed0da24622905c5e104e6183a5ccc465092d196632c85ab0a9e482a5cac267127d2e4e5ca8b9d0a962e625a2cb93168908c611883a0a2130fbc1bd9108a7e30fe421153ef86d60d2a961c3772585421e1f79086a7db3f443c753eb8cc2415a351c3f50b5613ec12586a2a7cf0bac85353e58cae1afa9ecc37721d1093610481cb049a079a8dfc6f50e2646fa9e3c08301594efe09581270cde040a9dec6510d654e9e74f8ead0882372a9d2c28105894e8e3778110a71f029c0548fff1c7245d40128073022a34227e9c0a10b763f4a9c4c381080a0ef23e6c7cd0e4d4dbe0538fff04560b0a8d9c02522b146562df93490c7a2b1c9cd45278a4e0ab6840911883e716fc15641d383e6074a68fc1831a3d455633093c6a23b193c8aa45358cbe14d2844c64d274540e62df938e9f53193c7d44fe586f246ca7b3c5bf0c192f262a58bc8999b09f47b390949533)))) (q (q (q (ReplayFast.packedGroup 6 0x61c60d52638a3a15542a789088dc311543704c778092011c63b43ff87fe32ca64ac13f1929493e06b9284a11b2e2c2a58b88992733149458cb4985b31cc6168c92957b14748468abd1582155455d524d81ee49a2925c38f06612e061648a32815702ac6318cad1702302492a81a520952e06656924b0a0e30248a385930b3e2e020d0c5210a3e012c04580310c7618f40d0819d02152af628e8abd2119492e6108caca3a7012c7fe518b8c6a166417f86cca29732f41e78cb4a07b020c9314c338a3a30ca750c357264130ce304901297030f0c81e43ff99861154619411b88561132055ccad0b3e18ec08d83ff229602aa3b5c51f24e502ae61c8043015618d42cc859f0a3e18bc5ee8033214605fc063933918be3174635836724923a8462d83eb18b20cc496a8c530d2a0f3c1c78c61028619e45c043ff823632b428f918b20824ce4635836707fe1dac96a91d32496328c0be8bf2a49718d43179249060a1a4c611d25b054a2dce668943f19811dae65680ab008218d431d863d0c5e1dac85b806924a91dae82081a30a0e1daa1ffcbdb018e00cc656904118d6310c02180ab0b32167c1f58c41079e0ffc92a8cad008218d431d863d0c5e01a403b807b216e2dc628392e887ff31046358c43267231141b086350c76147428f833125aa3f541c78c4908e2308c09b845516e20ffc5b951d38b32164c305518b995a046c2cf863b229740f41db84aca0db1a4c82cc5990b2614742b8944f0c2140f628f8330a0670a2c960411b995a046c610c36f24a92e966068c5f03222f725bac509033e03ac38dc1550389046e6568c6302360d9e1b38ba48237067c08d871b0ed7412c92a471b8a0e4954034943d0e36040461b411b8b3e166405583eb033e18d431d851f02364954198933900ee01ec1a8904b071e11c495084f1184232dc66080cd079e0ff43b58785199204dc22a8ccf090a13045ba4b8381c607125c0c51d17062e041ffc5490a9a0ffa804c0fb24aa01ec08a4e678c6a18ec026805108e132ae025914a990f09149314c758b2631d2642c3b1265931d631786b28c33147428f861898d31214a1284888e37148428f803b0e35082610482512079313e04590be83c307dc14681e09853098c467825e8e6b16642c98c750e6a510430647358e6a164c3d29053184f08349b847358c6a18bc5e5873497cf18d4317940b0d212b062a58ac0978f07542cc85a11852233c5e38c2705c2097c6348c85228e08d45f34c2794aa147452b85930f4a493452c4bc7978e233c16a8bcb03aa313a5e3c5990b42233c16a825f0a3a14840f5806f03aa013c31e828b178e0b148a39289184e30ac11a8bd8978f25142cc85a1119e0b5412f828b178e068461b4bc79796233c836473598521a42333c04b009e098a10ac2151932292439a82890a3a1484333873505aa08545e38cd10b32168428e8c2904b609cc6338570985b0a3c6164c4f8b321684627825e8e6b1cd45244c678c6a147431794390d21233e28e8521041207aa176c8cf009e0bb241fc83f18a50bb62cc85a105da41644674c4fa28e319a467c63d119d2f1e10a86350b2618bc2a387a50d222f1a617c21f20111cd639a8ca8985314742908a2b841a07aa39ac73514552f360d8913e94572814173895a944f30a461a852f185d20fe9258c4e8e6b08fc39a81df28b91cd628e85210ccd086632582188ccf07bc63f42198b6250da10ac21919a208642cc8593288a28ac41f9445144e0a4c2d0863d0a3a099417d82bd042a2f345828b350cce174c16b8734842b08546438157053e289c31785930d6a08642cc860b00c20dd44438ffc907f51146558215190e055c14f8ac50c5e164c51386b5190e08642cc860b0f4a09dc0308375107e3f62655d4450b2608642cc8a2b8c1a2b12513c21919a22f2c73382f5060208648338a2718fe518c6544a278a3a28ac5178549144d321e10c86350c5e1a3c6558c869ccf16642d0830105ea096a655c2190b261664306863d20ce168417d82bd0c5e4184a2c4c87978e3342610c51f0c5e441c1984bc9984231625e3cbc70a3a0a945e48bcc98f331e41b28363197131e68c58cc498d7147c9274c21989e14bc63048f991f233425e5c51d0a4248ba5d2c51d0a3e0d2c26d834897372e6c5c884c117852e6e25d84b51749248e655852318d523e663f852f196d233e9a4816382be058c81948a38c9e500a43ccc871919086628e887928ae1a3410c90e906ee474c181923b0232145c2538c63184205bc6254879a8ae147410c90e906ee474c2c9862f0d6a51642d0863d057a0b0c17e8e6688174eb452f4219a8ae1a342c9862f04322e6c205829d04ee5134a30440b8c6a16642cf863b0a3a0134025805112460fac23888cf10f223e210cd4570ada474c346851d0a4208640f585990b2618442058bcb27b2516c28e804d1146248c41f925d03be23e463c8c2908aa31daa2dd4570ada474c2cc85930c2210744418fd8a7b3474c2cc859328ae184420e851d0a4208640f585a10c5e42c412d829d05ea51828e9d1d3155d2e6e28e8b9aa3a7474ca2f4b9b86ee2e6a8e9d4570d1a1474290821903d616642d085930c5e0a749ec82fb05ea0bf4858825d0d6a4944070837723a643a29ecc51d0a4208640f585990b42096ca2d827327b1518e1208c90a8c31ad48e9545fa8ba) (ReplayFast.packedGroup 6 0x21ca409cfad0fbb3ecc598476b84e6403a265c5ab0d51005600a8fdf11050bc62d59062802b0054178876a8697339c6e081711b610bc600a806d003601c426588e709a6128446b881309d60bc446987ab09da11ec46f834b10f22312265c7dd0996134c55544cb89961f76036801b00e213c425087dd09c220fc228834711360aa444588a122022262450c47f10f1226e038801b08a20d1c23f88a505d21eac4558879866e3e5241fc83f212e229a41fc2a909ba224a3eec89f00da01ac00b801b00de01c41748fdb0f5619cc7f0891b069604a447b847509c2233419b8f051c5a0a3c7b640159106296c03785eb05de089400c80150f97098c3d581ea802b01ac00a81ab09c202f23b5c8a111d6249415488ae8eb316e461746958c9e432230cd0f10f95135e027804b0b46166c13143dd82be0a049a442098066010c932409f80ea01e498f405b80b6027c99680c503433f8c2cc92ec813f082402d80c509ae186404f83dd007602ac190859322de0684a0f93568c33031405583210b3e18ec2c983bd234212b204fc20900b645d405583210b26507c26b809f0412031430c81c5060a0bfc8c582150c6a18bc26f869509321bee1bc8691092d1a5631e85a1057a02ac190925714721dec5274619813e233c02d8209018a16642d0859300f601e40aa8c4f05fe1dac131860b04f1027e26b805b0c7618f404f805d094e042a26bc20900b6031496d91c887bb0c1c04fd27b17fe0334645405d8076148428f8caa80b72fcc068805b07ba0174242861909ae322461580d1191a11540638bff01163144062809f029a1f7204fc0d1018e2ffc0458c51018a02ac1908c0f10f205dc04f8c3b0eb206741e490cc89af01741ee84850c32022c05583210a3a305c26b88cf060e309462e8c611792316422a8baf0422313226bc05d07ba022c26b88cf0c6a305c3178695090a186493f925b0a3a2bf457f8aef1246324a26bc8cf107e135c61b828d18fd135e46782ff1859121631a863b0df611c202ec05d17e50f765f980d31982016c5f980d1018e031410483dd17fe05543ee43dd8412016c5f980c7090a0f746044485860e121460b88cf144e226c26b8c07180614bc5fe489b919e00fc44d892310cd226e63e8c97051a2102242cc1706ea14744678307090a21b426bc04b02aa0dd483991d307c246da242c0ab0a3a2fdc6038bfd18020a3444d8afb1132148c839820f17f508260458c6280b72fcc02d850900bb034c660405b97e6034c31a863b00b611c426b8c1f1981016e5f9808b17aa2f6402e820900b6143461242098a1a317202ec0ab0642167c2c983c50a26318a02dc4f101a2031c045805b00ba02ac28e850d17f2314462c8c1704120c5c22a8bc9067a2d3c5d78757064a1e042424bd997aa2fcc069808b01560c842cf85930782316c6188caf197211542838cb9015632ec1cb8439167d2f565f980c701a6147428f8619069e0f9c60246fb86d249720d7c14d0389022e02e80ab019e0324605808b24ea2f5460b820917e22f841ee8be9062e14bc0d78bd9264e2f6c07b8bdf17c60cf437d925e97c70f745f4845108aa2fb4284837523b52f7e04580cf035e2f6402e927501922f54605820917c2305c5f883dd17d214bc5ef80ab062e012c062851d17ae308422a8bed06ea40845f1828d1481308696f87b097bf02ac28e803f120e148c5ef41af8116033c60580c917aa08245f09275182e2fc41ee8be90a5e02ac93f8bdf0a4614740d789d081174a24064808b18110f761ee8c1e81174c9c045492381560c84491852f18ad022e045859f0c7649e42564c1f8a3a147c96e4c1786ee30ca608c31706711c5638a811c981703546484bf586aa417a3ecc35920bd02ae6569339195a147c96a80aa8ed718d4317906c87fb148464787d918d90d9e7de9276815702ac0f88c110a42075c5e58c6c815730446568c210156147c1b383fd24e6053c6228bec87fb0d9c6568c210a3e306c19883b7250e2fb21b3c367195a147c1fe8331195a308463580ab09f20edc9438bea87fb02ac1b384f9182232b46108c6b0a3e49b4939814f188605c45f54367995a147c9258cad184231ac0558c3d184232b46358c791822307c1b383fd189202ac0a0829320121dac63b8bf300be1dbc0b88bf5182e044c6204bf598d62fd40a78fe718952fd61e48c191816100c1e785f517ea303c927c0df26491dae3b58caca0133084656851f250e49cc5f943fd989202ac0a08293195a31ac28f9255066201ec1db927518ee017c3b783fd17d605c40c18c4298ef00dc019928a98932f2c63b4c3d818a493c93a808b25a10d9e1b38cac983f30f460f8bf0987b32b43b58c20982332b4610851f182230f49398bf0987b32b46108c110c6a18bc34a80ab18d6147c19883b717da2fac5f1867909f213145554c119822307e0558cad030605c460f9009189130460558cad250a060c0b88c11201230f2942d285015618d43178695195a308494393211836495403d8c459fce05c46225321995a19e4555851f098a0cc2621cc191fce310a942c0ab195a3084635928524da4a1e0c180aaa50b02ac6568c2118d6495403d8fe702e24a1a610ccad18424a12945cbdf04222f8a942ccad0a3e164c942859f28754a2606b80d5249e313c6455285995a18ec92a859f095a01dc85e4cc39986)) (q (ReplayFast.packedGroup 6 0x235e322942c8b07160ca0e48d38c9e4df2466cb6f15c1004e0238012913f192c44f489b8bbe226a462c14725d122e60a38b70915f19248a0457f85ae15fa456c353182122ae0648cde914f031c9e3419d833a43d2452c64f1fb918ae327862a914316bc8fb42bb81320aea009c1c70025115e2df8456913f1a6c5a6489b87024de244cc69b26b9224e34e8dde800704dc001488380724ac243ec01506f2085c8394873840248c240fc0d717e9206640c87c3103d083e107830a903f292c050806b1a7520667a4922b03b23b4c9a382331e3a4c747e4480b8bbe10142df838509923e9a39fc015272a4102090c121105e207c028804b07120fac2ef85c52646203c031801d103620643ff882527d61fc43d4873f10163f8c1e1473f87f216b439f481f89b60482407c5910b2a0faa090c82f1036008c034880f103e0484405832d07de20541e3c4b1064a3e22090c81f101e206c439882b0b6221f44128a2d1046048440c9063102904861c28051009e008c033806902420f1c2c8918490fb0e1401180690b7e461243bc62d0c6211c2439c02300d20e142e091848e9b050409f867e8b0b416c20283810bbe147c28e80ab25a60c841f5914720710c762329134849b03749744237846e50945558475138108de4d589a908f626ca04bc7d707d2025a037c5bf046e428428e909b242e01bc126831d2441159e2b390988a8700547ec43d987b2030405e8425084202542f0931086730054961400d8dd61d34057800d067111a600a820b02922f2c027854303ce07ac7fd866d020604a423684690c8216141418569044a45122a1cbcb0292082c01581cd0a8604a4234864090db04ec14a432b862e0d4c19548678346049a430c033018e1b3a387c11d0e1e0b7a240c049090211d44e447698d6242e21e9c5310ed20f4a42dd181280d215e7b78d93079e3dca428c03500663382425c015272a4762422c24504863bf2420cd891b0209046c9483f802a2b1c82648319be2060c6984805939e259c16c8978900300dc8b4473d826e047a385c3f907e22c5a30dcd3d1c723c7a227c6510a8e1524347866d14ad111e227861b088d19f600a807f2042085c3484565851649da038c21f23c24252037c5bf0bb6104c036c5650c1501ae8ba803f9c720c3a01dc305060e3cb200dc21d05924d5439e9094803336847c082471e1d005e2d183c0802b0054439803b110601ac00d8071007e218400b885b10020bac27687ab084a21441a3886d07ea0cdc7c840178076220c2758800802b01bc036803b110619f414f88771082005400c81e71062005c385884505ca1eac987886d0252077c433806f00e2152c2bb8e171d660a2c77f470b8552215a33ec03b110619ac774880084933c6469082391d8108c611082488083077c25b403f89a600ec441403d8b7a1774306403b846200f401d826710e500ee01e804100d600540378279007600fc7608d2104721c2c78c422f82ee3942020c22f10f900f6117887d007a00ec0208805046a34c416882310bae19f44224805807a0104118803f1d960b44422902305b60be47694041807600fc85d403d807a08c401d803f0082211442082dd21564d1a020c2c9007b08bc43e806d007a0104038870b241e37c47a9886710ae0c94220884b1ebe409c250470b85a220fc4258231043a175c422935505b61b0438c42858c9a411211bc5db13c508be42b8841045e08c600a8830845f2a9c8244061a0ae0f445db4015846e215c260823710ae193400a8061176e1f6c7d2822f050a137c402422f846e215c326801500c22edc3ed8fa5203d018611b86a1046221cc03085bf04e6010442b82370c9a00ec433884b059e0c94299941b014208bc68d467da1822102142d3eb112508de43e8867046e215c16882310ca21ad42e0884b064a00ec020940c846f21144208237050a21f4118865120c221ca142c237002a0b6411882c7266a40143fa867d1222242c1429043120d19f61638015266a1d0c3ce887d10ae20fc33e85470e8a21ca33ecfa9109518761fc8f8a846f005411b921a8afb17242fc445d8b7a4ef221bc5bb1f8110d6168904e868b19b42b1868e850b158c3a24237964a0052118c857108208c41678236846308dc22e8645002a195c43385190d3a42a43f08435050a1f1c21587e30f3a15f43bd85b9003201bc422887310b608942f082e104e6096c0f58bc71fe2212c25e83250c3a50a41188547068a2142142c45d10ce08dc00a90a90fc21dcc3f1879d0cae16e432286a10076010431482852272444443985d510a240e438591f9109510d622e8867046e005485487e10f361a7432b85190c8a1a8433e867f1caa10d43e3827b0ca621b43ca885a886b00f40208437086a37fa445c6450b720b3c35248278b921dae2d5921288bb08dc2dc889f059e0054331823711ce193422e9213104e22b42e485d5054a1dac4664237846e21f243cc663148908de11b803b008221e445c85c1070a13241e2487990ee21e442b888b204e212a445c06d007e01c425094251db2215c00a806d007601c42509425230e21cc1398d4b046a3c9a43cc2d1002a21143bd8840907f1704264803b00820e141e2423790fa219c43b884110ae0aa41928015007601040378071108a0b8416890e10c6641842bd8873107e17247448d41046e3d4241fc8670aaa) (ReplayFast.packedGroup 6 0x177c405842100ea01cc06280e101d607b408c881105ea411c975869690233ad473f8eff1dee37646bf81ff0a460d7c09c80430ac1202e03d807d06ea04640f6869705ea3bec77b84411bb11e7e32890c3241e3f3c199869706de0c04309479393e2077c5194765a41e1d161688a4e83770b5429481bb10160b6c16c8765140e223c3a289628ecb14a416a81bb10160b6c16c88110f26117425785bd0ca2430c51a85471f521e7c3b2832501420e6c9ea89ee8f2715b44b48a0b112e18542f082730f2520462de87a513dd202e90782d114660b54853920f05a214a4423840b0e8a25120ddc2d5214e292416a90a7241e0b442de8529101615b420585e104e6414c9f4804b01c22bfc2a183110376256a405c2d5214e483c16885bd0f4a102a3a2c5e10e8a09cc2b686150f271e4c2a183108c2b06ec0de8afe8387070c0e0880b15fe124c28a86149017070c0e08ae115fe106c90f424b89fe092c354415f8502057c15f47018e020c2a36ac325218e447230fc6b70d7218cc8b541dd843a187a02bc05705a21b5456290610c66480c4ad405790220b4440586d500ae12fc5578ab9098e133c0ee8f7b1545015e405881109620fe427885f1071e1b5455c80a1064a193c1cd87610eaa1dcc9b0805728222b2455f8aa30ca219b426d8fb5083e3e2a408c6d51529202e36a8a730ffb0b443e147fba6a21fc23fcc5c11a624cb47ad47f780f6449a2d6c5ad07f24f023decfa527d51dde9b5891c8eeb17843c9431b86e60c6c197440b88160b6416e89f08ee3037494a474d826e0d5c22a8c68891304dc2448715a0fe1cf2056c51b066e1ef2005c0d70cfe19ec3a69068801307d48df86e9015a002400587148edb0544963475b8516048a390c2db22d91c7611282e104bd1c0e13885430e031944823869310fa0c32294d20f0b7a14a22c3c2d114b114ae3318b008a5319b42b1909b0602411a226c5df0b7a182a225c5db0b7a1692223c5bd0c2110d61bb8426882f0b441164411814e46cc0544199806600dc01c80351ba6338c1db8dd080b30b948534005800a0664163887b00b22192200c5ab22ee4faa1d0c65f0935066616382d1240e21544218033006e00e401a884910be3f4c10f8773047a111c39087030eca066427c839a855b3b7476a852f1d6d065e67a8d4b08aa351208dc08d02d901662d88b710fd5015e32791dc80ab039413c40539ff24a6a002c00509aa2072011c2dd121500160118197055a046c2d9852b0f3e1d943bb87970eda192c2788033007210441d0839b169e161c42a805300aa016402b8039006a4fe422684890c421e1c3ad8005080215242984411897a133c468411b8b6614ac3cf87650236130c5a7411b8c9616cc295879f0eee046c461864b0b6614ac3cf87770236138c408411b807200d425e811a8047065c21a887500460ab621a84d51051008e01c80350b62192c295879f0eee14a438082ad004611cc246844b0856135440b40238b62192c295879f0eee13143cb876d007200d401184110a2e06fc26788170982046a011c19700461c7420b8771107a133c2688837280a20ca3b8c6970a8e1c9c44e84cf09a22244a0288888e3b065c3fb87fd267e1fe2011c4150a2e070c0e08ae100460cbca184417853a0a6c52284170a2d0ab615685b10a561e5c262876d032e20d438e88e3267e223238ec415099e234438e85170852204238ec4150ff6125424986151392151c3d386d311850ab62d882ad0a551c062d8852b0f3e1ddc32588b3098200e401a811b099e22d2294c1970b6214ac3cb8fdf11023e94828443590ea4c3432884c709a611749de86b70b4e0b1c16888491102173c34e851b006e210c10f823d0e3a1c643aa903b06f614a421a88708a5313444644435806e00e42a48528832f065c47d84d51041065e0cb84b511b9065e21a88f1032e237221ac4df1041065e0cb88cb176e248401c803508ea111c97c8770832f2ebc48f8197117a2edc4908039006a136c478866111ba11d422387711f4a415c4058914832f065c48c84f1006e23745d987750f3a10d20cbcbaf123e00cc01c89050e02065c163920f122a0fe41cd87610eaa00dc41d4905806e1e7441dc8dd086b44744824197806600dc01c80350332065c0ad8fd30ee610d411e87210eca0e6c27c844711b910d65d7891f043e087452b843510752ede2728820976700e401a9425088d2ebe16789050b6242a45b8d0810a552d3e019803926a514ae01b80390c9614aa5a6d02b07412c9609a828b11ce4afc7f94015802a40fa176c01505d9058e00a8162962f0054a244aff802a2eca391c0150e45185600a861495fb00548ca4343802a0d0a0b0c01502c1088e00a8222882f005420b48e1802a238257dc01520ed2bbe00a906e8137005404d4ae1802a4872567c015247d2b1e00a920c954f00548654a45802a43aa516c015216d289e00a907c941b005483849e3802a41ca4e4c0151ff91eb600a87ac924b00548184923802a3fd2018c015006101fe00a807e8dc304dc370490b83be242a48dcd31046a3b2a488ca0d05ba0b6c56747eb8c961faa485c4b7206a4552483c1ed225e083434b46c58d8a47f247bc5d50cc21afc7d9908691d700541ba900691cf04d408e43238c920c8a047c59d011d22861b090848b9b1734450481f8092207a46fc0491d41))) (q (q (ReplayFast.packedGroup 6 0x163419a86851f9e1c8c29f880f094e295c1288f03055a14c42918b23161e0fe459645319d62353c0b88e74866b001432886b50b220b549a1802104ca14d427f82710a1e150c2c685a70d1e297c32a866d14ae173c52a8561066a29642a4934b0a6115862e7802104ca194435a85a7000a203c05c86bf0fe215842a4897c8b1b194435a85a70a8e15a452f8a570b9e197c35f87f10ac31ea42fc8a588a6b008416a84ff04e209bc32886b50a1e083c841806b000a0c34380866d0a6a1a5c809843520961584271870a8ac3352476b82391eb514d633b868122f6278c1ba904b09c616343858e311c0a3e7479a80f3206513fe32886b50b220b549a184ff0815144e6a48f5b03123aaa27fc6510d6a165c16a82c100ae059c226440b881628ca087c077021d113e91291c5021f01f413c40218ca21ad42c882d52686165c84186b7000a0c2c187829d036a18a401083ed244a144c21a8667038a107c1ba85610d1e18e433682bd0812295c32886b7095e420c27f87910f161ea47d29051166a2c4c597844f0b59008632886b7094e18a416a820f0ca2420c35a8597000a0b043b2859705aa0b0403585912686297c16a830f037a06fc2cb82c106160a7414d8591219e1c2c2b08021021e295c0d2880f066a1e4c29a470b8e162c44593470b8e162c341fa8b088ecb18a44a247379ca239bc386c5f51ce918a616486291e31199e91284268c530b54328908300d6083c164891a8b1b068c8254561817235f2107c2d503b60a6c10743d58d3e158416c8bb107aa2d4a2b0c69f15a62bac1eac21f07a9150657982d9177914a651c8a9505b22c7c2e482d90cc62c74585905707f21fea287c5970b22199a226c94305ba249a217c039006e00cc688440988122cac57c82d7144510262048a0f05ba2b32204c2db05b22822148c6512106299a0ddc2d91281043e336936b0a8a15041b68542804307b4491866d0ad2490429f401b836a13f2009c663052100163288529241e06ec010842f000a004c00d82c714d628d45398a012669006e33590a705ea1a4a009c005002600840dd845d095e483c16385290ca2006c17a86970d26151c32a866b089a102452085cf021e4052204c2c7266a1d0c802879d0fea3ea48218a8c8037008410f8005002606ec22e84af241e0b1c29490a700361a5c226840914824cd43a188a5151910262a382c70811113610f8a4904fa0a9c3a188a51529006e85380130b66146401081bb241e0b1c2de852905260c0400d844d0f4a18342ef850f149215fc502450f843e143c8ce8a368a1f087c34f857f266a27d49c187428037087c34f82c710de290455f801b266a29f42878742889b151c9078301053a0a4c8538013004206ec163852908122924443857f15fe256c3ba8a048813410c087c7f10fda1e747d78fa9266a28e200dc40906021ca42a14005800a004c2a385290376006c010844d021d143e2da851906f6224c9b287d5157e3f7c4fe410f8042087c21781bb0a5229ac28790050fea043c8218a728a1f10bc907802103760b1c153827d1469113610f847308ba12bc90782c7089a29d445286950e864ea2226c4af06f611345468fa923e210da226c37b0b6a087c34f93630f2e1d7c7d4900b268100162178005002609d40ed920f1c720bdc18281bb1f9e45ec2b08ed2800b14a490785bd08ba06ec009842f000a411c33786130a1e3f443cf40059f9e45ec33b84af000a17c414d91a306060bd418081db0f4a184c897932d0a1e1e7c06280e1102211342b0c58d0ac23a6c2918e968b1b37e42918df28ac3158429181831a6515860c18d38889b011c7688e771b9e3aec7668d7906be080c09c82430e61006e2ef85bd0ac2183413a844d081e10243868561241e177c2de860d05ee0c1413287a5085e4ecc8bd8013037616340108a39003627da2c6c3251f9e34cc6f981831d2d15862de840908e6004c01081bb08ba12bc90782c70a8e15bc2b083ed081e1c342d987370c9e3ea419286950f2e47cc314858c8e6f008439b827d14711cde01081bb241e0b1c2948a8d043e043c1538a01152916367e6858d054d1c3621780130a32008490782c7109a087c03f849114c62994087864f085629cc43c8a348ac316f4907842f0bbe4ecc8bd81bb0c220c1417b9010885f132422e437f805a00bc141437d80fa01e424c42998baa40548aa90430cc62bb2009c0131572043e22e84c70ca2430c907866b214e177426e84e105ea0bdc34993ed088d004e54585291562483c16380210ca216f486180130e864cd451f401394d216ec050886b0b9e146c10f869f0cee1c7c36c93e10f5e08f49aa8a7b06fa0dfc13281fb0bbe1024394860d2766150c57f8547025e10bc94b80130e1a03c40878737022e0a6467240218042483c1688a54804300842a38765241e0b442948a57037611743f48a5f0ac2132452547e9a41e0b443358ee9128915867d487e90f2d00862de87a5241e0b442948a5700421e4c2b0479f8c2618342ef878e80431174263802103b601f403a807905362b8424c866f208d15862de86510eca1e7c86187a5037619dc907852908ba12bc00282d10be2202c71c8301060a0bdc0038ee71d6a39fc77f8d151dee0814067813f0a460d7c454856090171e7c32890c308ba131c2de87a5037619dc9078529095e00142f886130c1a) (ReplayFast.packedGroup 6 0x3dd476785231ec914d601581148a53198c32f866115d9144e27c8e6e8a1f29cc52582db13e5140627c8e0489d70a3424f44819b9636ec0b88cf288d313e4206ce6f06a305bc702433b9d1e3cdc27c8f3483bb133c240846909d6103419d866f00420b1c002865103ba0bd41a88a9507332a241c78fb5151e0e6417384ff85b228e2173c5c91ed613fa0eec46909d60cec54a866f208e151c2408469081a0cec01082c7000a077416a82e7240a2a2454784ffa3ce1ed410f86c083bb0cec544833b000a2a3c33786510d2612440108473208e151c8798481081a0cec16383f923ce1ed47d2921b111e13fc0ee8a0689ff151c8f387bf0dae0fe45538311036a12e4280448186761d140104469867600841688977000a0cec4d88021058e13744db85a912c5103619d802105a20b1c0029207081a13ac227cb0b168e2d2c2d48ad0881b481c19d898681bf037406f8310880f17941f543d585b624c21e6c2db23ad073e0e7822d078f009414143998b522b8a1b6c5a914710cee903833b06da29cc275894686db00149038021067629b41688a4b058e0a4219dc33b240e19bc01080050ca23ed41b684db064a13c420f861d09e2107c19280ab0b0e29fc050869f043e0fbc2ac8d3d078e171405386b1255d0db619d84b1240e008416882c7000a2acc52a836d09ce2ae42d48a3e86db087c34f8ab307f216ec278841f14f60e7c2e5837b0ebe32fc81d435183b647bc14d904686770084168833b099e294a19dc4cf240e299c25f833b0b5e087c34f8005154a146419284db14ce29e49db85cb07310cee0028aa884f74924349426f84b211a40d9402184f6194484180050042292c53682c904de29cc148c5c9218228d2137c651210613944a342339ea64e347ad4021867609ec13786510d6e131c01086b521060014050823305220b241a88aaf09ca0db21a8c651000a420c35b84c704de09ec19d80a10d6a0084119829105920f32148ca5f14a6293c7ef866b07f20c944f88fb509c2099c20f861a8467028426385a7095e0d445298a4f07f20c941cd87f905221d84119875522390d4628c84c706a10f361fc87f886a30b2410f80a10b4e46741a884e306db1fe41fc894e86a3107c1a88a78867709ec137865100421ad42d3800514b22a3c164833b158a193c10f8519233a29fc26d8a43153a10ac43c433b800a13944aa427b84de194435b84c700421ad400280570d3a09ec132833b06da0f3455489ff14862a3c2eb821d0cc6193c19290150ab21fbc53f8773282a136c54e436d85c20db418543cd84f6099c150802110320b841718926867709ec15086510042420c0028a6d04ce27cc170881884f70a843288021210609ec40c82e3128d09ee02b826f0ca21adc01086b50b4e165c002827b079a2a3c19d8a38879b028425783250522129c16082e312a90a462e483f923d20e6a13dc05704de146432886b7098e008435a8597000a28f49a08aa90cc6193c2e4827b0f821d7a13dc5c90d3a12bc1cf8a79094e136c80a82c3152e1fbc13d90d684df09bc02b80050ca21adc01086b52106169c263829114d22a945598a3f06770fe42e486630bf6406480b429184de194435b84c70d6a0014132833b06da0a44559436d8b2e1644170904f21620c3c6be9301016e403c825854286a30fe47ad433b84ca09bc002830b05c20b8c4e9829184ce27ea137c0051566194484186b5052209ba156c13f10e509be5348a55059209ba148c6510d6e131c8418a6907f22a92038ca6914aa2ae416480a11fbe27ec51f826700e109be05087f88473076c8f7829b0d2d083e206840700fd01ae3278ab88043194435b84c704de0b2411c8021041e0b54328908300d600147658d311ec600dc0ff8291238a107c227837506d20dbc1a883c9047e1a5c7af8f571ea60c1c0248e95019e05048d8805f0dd21d74058833b1b22094477a429184723d8c16a8651210601ac698820f1d9609bc01086b50b224d0c0028f5b055a3d4c7e7868f052219b455485410a9217cc5dc90c115e10ab61c9852316c20b6456b42918ca21ad435b8697060e1da211cc26f0542008432886b50b220b549a19083000a085c11c91c50aea19b49b58703141a1c048d582c92172102211cc26f0042083c16a8651210601ac35a85912686001403b807b06a2043c1bc837706da0dcc11f842f09fe19bc341830d04723cbc7658f5b1a623d4c7ab8f5f03fa034c1c98049062e050c36f829121f21ba42408475114e0f341ea423984de194435b92a10546083c16a8651210601ac15682391a0513fe1bc837706e6008403482d50e020c1c287807b023213fa287c2d50ca2420c03590b91eb634c47a98393052113fe32886b50b220b549a1802104ca09bc35b90830542169c00282a3094e39a46dd8e71088214a219ac1891a050ab676582a31c8909be01082d50ca21ad42cb859509fe143c137922b057a18e431f82810e060cd41b68373063e0ab219ad22b0d1e4294156d229006109be01082d509fe09c432886b50a1e083c841806b000a14d4183854304de10d41b782ad1d96344c0c48e78855b0ab46a18d4f0a462952156c651210608e47a98f630a460284587426f804214d418382d50ca2420c035851300420b5427f82710ca21ad428785350a860c1c14e826f04ca083c841806b0b224d0c35b80050e16)) (q (ReplayFast.packedGroup 6 0x1ac428184992476128c25286410173073c2d240ad802601ac33580b505d6008405690470a8e3f7c16385e31262258c84a87430db21c9c4d740b5802601ac33590f30ca21a4c7ef81dd000a4d0c2c893bd0a063f4424c807902aa5002056c02105a2293c01082d103ba2944215801300d619ac82385470ca21a4c2398a55016a0b9a035c02105a201ac0e984d5128901ae0e9806b09aa250a035c0b9015a008416382d103ba16a403541d3815a008416382d103ba02e403581d3097e083c11d8a3d266a1d0c4a78763073e138c53c423b87f2087c2d48a3a843f11d421193ea841f2944529847527e24faa0e9c65105ce1944861829080d7194452f8a490ab20db43288aa30cd210ac0358aaf096a11d434f862b157101ae34f91070d8e29cc0508ab900d6146429986e3041d02e60568a9500420b441988a4e815b02b40028a42816b12fc34a40ad804200142c38021000a07741638a8f158a2a7410f842b22ae2acc28c88788027077401082c7000a194414982f5016a12bc11d869f015a02e4521827d04de2b1454e82d90cc6087c99a842b0e861d04802871f0e661fd426390c300262aa45368475047a18ac390904303a509be11d800500420b1c14980ad05ea02e45218ba1266a0b6480287f504de4cc205ccfdf0f5602e4155c4e512d502e655d857f13fd02b611d869f00420c0417a81dd0ca2087c05c8fdf26861eac2f482ab1476290451b80ad218628d2155c2ab04ce0b5c78e42ab89ca249a05cc333004202d40ee82c7017219445248a3b147e193c21584af098e430c51e8a3527d611d405086d51f4a083a05cc23b043e0ccc34f802106060c0417a81dd058e194413e833900d62a8c55c842b0cd2146437287c70e824254155895b140a056c05c8a852186172c9f08a7286db430c53943398476008416385a886670ccc54a84e512950cce11d802106630b1c1b6426f8536008405a81db0cda08ec17a82c7000a194426390c30732298a11dc02105a208ec52740b9817209ba11dc02124920c0c18082f503ba0b44163800506623f7c9a187ab225e17a452b8a5114b227c452687930b5e087413384b71cf6375c3d1818304750cc601080b5095e077416880050662297c5288a590f7a1e2c2638a5307f23efa198c02105a21944173d0c31495083e19287970e321d7c7d4839b0b0617d43bf40b585ce008417a86510d6616449a185c105a2150410786510d66170405a92a500420b441988a4f21a62952198c20f0ca21acc2e080b5254a008417a859126860cc454a90d315710cc610782e70ca21acc2e080b5254a0b6427f90d3147d083e1738331097e083a198c0210ca21acc2e082d11496194435985c100420bd42c8934305ce16b425a86c705b22b5426a895e85cf0a6c01081db2492194435985c1016a4a9417a830306020014674916f1ffe4cb49c78d7d05060b9c19984bf097211a4346852306622a3a199c0210ca21acc2e082f506020c0c9248ce922de35f47ff856086631c340ba8fea85cf0b9c509826716b90b9e25f8a8a85073a646fb816f1cc502d601082f50ca21acc2c885c10b264924181829d03ba0b4405a86850d1a190417380a7066212641b5853f050633a2198c0210ca21acc1688593016a1a142ca864105ce0cc426a89008507008432886b30b820b442c980b50d0a190417380a705050b9e01383c6850719443598593016a1a14320802105ea16449a185c10b2e0c0414d82d1039a096c28780a1041e12fc6a6420f80420bd432886b30b224d0c168858c839b07340f540b580420bd432886b30b8216549248303016a33a47ff84ac816b00140ee829b053a008417a83010606194435982e70b261a0c32082d106fe083c2e085912686165c14180b5179e02a4199825b039a28aa05ac00500420b440ee829b053a0bd418083030ca21acc2c8934305ce1a0c2c9864106fe083c2e085950ad24dac2a180b521f60d1c256929907b63ffc07740b59afa02dc05a84ee8507194435985930c82165c2ca85910812096c0e6828306630424256420f8d06164428b837721d24dac19c820f01c20d1c6be90fa85cf008417a86510d6616449a185c105a21a3c336833105ce0f3422785419496150453945ad80420b4454a8b0b05b22b42227c3cd0ca2008417a86b30b224d0c92482d1089e163654a84ff149d113e25f93a0879b194401082f50d6617049248303079a113c6748469a65a145c544444f897e3da21e6c6510d661704010924906060bd45338517265a33a2173c6510d1e19b4198802105ea0f3417384b51efd0b9e01082f50ca21acc2c893430536076c2e082d1058e001454a8a63151e293c1738a8a879b008417a86510d6616449a185c105a20b1c00283cd089e12d4328868f0cda0cc492493a0879b0a6c328868f0cda1acc2c8802106020bd41e685c121ca45bc25c9426879b008432886b30b82492418185bb066612e47ff932d1d5e11a47cf433380420bd432886b30b224d0c2e08303053a0b445ce84b509722a541e68b0a8663008417a86510d6616449a185c10b2e49241818301053a0a6c1688333066201dc1b7802f0152145c0f5825b0b1a16b42dd84b9173916ee01082f50ca21acc2c893430b820b4428745ad80420c0c92482f519d116362048ce88ac3001468489f304ce29b22acc27d1491150616c8a348a47) (ReplayFast.packedGroup 6 0x3f4427093c28043125c7ef837d09ca44d40028fd1170a45e401092cf02ae150c08c910503da0d4417d830109c21b843ee87f91bf636a41478dda8ff305bc0c28e5e8fbb3a5472181791b95008624b8fdf1fa20df42f8827909ca45e418886cb09c2125c335837d0f2645ec27291791fbe1f747e8802106a20de47f18029004e4abc95d90fd1fed1fa64ac82cb12891f7627291790eff45ec24043518ec21cdc1a8816f0efd1f6616c83c68f9718bc31e863b14591e8e6678c6302ea312a299c0d50a651d7e0ee875f0f451ef60ee816f030e39ca0eec1dd1c85120624087bd21391f060bb81791a611efe6dc818f1a011ef6240816f0306340a3ddce371c3617d471845698bea3e022a0c5690a811ed67928f091e6a38c43da8d9a8f73376c7808ef1052a38623dac0cb026a00223d9c28f051a3cca3b4ce291c320a2470f442785d209e2010c4d30ed2125c21380210999109e8bd84e109ca17c47e884270f6618743414129861a06cc0ab81288f67142c27291788dab1b541078e948f473d840b98e728d8f1b543638e928cfb039433e47698ed21e8a3d7cd211a9e17d46a4479f8f3e37823d2c5eb0f951e8e26984968f3f382c2fa8e048ed345ec3b447979f363ca42fa8fa08ed3134c2708768884f0dd421347938be21474a048b728ed31da43bcc00509991da627287930c3a17c420f86838d061da43bc46839d521a0c6e247938cd601ac1bc82f906061a4436686310f17166c256436d9ef20db23bfcde10bea382a3bcce6d1c0605bc7544775a4d630623b4c18702ea36d2206c40d1d551c063b28e8a86db0db475743518e6e0d443b046bd8d7a21043808f1a8ecb37840b78e508ec33fac745475f830e06340ba8db08eab445c8e64745826a14fa00bc597002d0ed699c83b48e674ce43864727877e00a419747238c361b8204ec38701391b864b3896f12c2259417889628dab1b543708d2d02e2396a36ac173031a1b5238fce5d1bde05dc697471984ce24a2386c5930b3e0ef21ccc5930b3e0f120afd22b02be0e62385c22b00611c0e2d08c288e03091c770468382f638fa30ec5bb0c3a0fc44cd453f851a002224ec0450a7d0fee03b807309390fce88286830ef10e561f983fb13350db63dd8db702e233ba1a5c39506960db49c58daa8dcb33e40c18dae8dc7428c5ee945317ae05bc5ed46e1831605d467d46d5831233fa363cd0d02fa3902360cd0b03223aa235ec84510811ad692980708d2b33b40c58e028d074d7c1a3802f03cd1a0659c8b7916720fc45aa457fa5fe02922aac6810aaa15fc67081951b911a063408189030a063467746819c9e061c0c58ce68aff064c68f8d0c8aab341c68f8dc08a9f15542a78b5a827715fc09d4667829604121a6c36b069903be07792b8812b009c04a92448ca30a04018462b93ea0fd44fc439387262aaa314c035007200cc675453f809214fa09dc13b1b4604d46df461d8b76262a30bc5f1276e0fd48fa455d806a00dc0198ce28aaf185c4ea854f13a115462ab855d0aa22f1230dc61b1e62389c1468ef88c37186c70e82891c29186e145828f1dd513b661f84ed24dd185e2aa940e8bf7165ca1745f3840207d473e45cf808a173a2b4c0d50ad117962f590e48a8315042b4457f827215fa2a0c0d90a81178e0fe82051d7d02c643086e70161173e02380431ab916b60d484708b1b034c0638d9a8acb1594555413b827604e40988e0e83c3071c0f045618ac235c40638d048b0f161c2d6858c8b770fe41fa89848b5b034c0668cd28b1b342c0638d728b0f033c06b80c919ad0a4617382908b0738347188d63255238ba2bfc13f0266369206dc04b01b601fa2b4ce85231e36122b2c54f1769158606780c919a914a629490148ab342a43259192827b04e409e4541819635ca1d6c3ad267914fe0218d608a67032c0688cd28a470114370413d827a04c4708450f826605046d344ff80921f62275c241048a354225bc5bf271111a60aa92c6889f009c96544358b26167c1e0442388463c440fd8ec4884707f41008ebc879b0f34211820303ea3bba211c3cd1dbe07e478943cd83ee08141008ee2878f3bc40fa8f14875f1c8c1bc910e873714141d787f6852b04c41458565257e0a521ccd13d00610e561a581890f650e4e15283f907ea2cea1bfc67508e10db60bc817d19c10d2e71d834a8013090c004433986720db46a683911a850db61c983951f190ce67c58d49072e3e6a199cd8b079e3c8a198ccdd079e3512173cd59079e380216cc1fd04023b02124c2492176246a148cde71ab236ec6d48ddb026a13aa117c22f1a4109be3dc85f6847b17448f5423b825206ca107ceaf032a343a0eeceaf02f6372a0e9c63d107d073e7e68fa504fa0b6484740b58b72185a00ac04b002902b607b8361249a509424440718b3e16641f5406b82aa1262009c7dd23350016328800500420b440ee806b1fbe19ac0098693208e43cc05a82eb03a60bdc17c80ad22f61af486184d31f6a3f4424c80a92472178c0e786b30ac2169c69f80711565074e9ad84d309c20d1c24c923b247204242f190dd21f902b60e9806b002619ac87990470ca21a4c7ef81dd00420b4400280ad039d074e03584d30ca202d4035866b0d66170417580130d26411c0ee80051fa2298c0548435151212e44d883f90142351a0e7c66b0ca2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d43ca8461081a078415bc00902da1d920f0c53905a60ad48e6416d856e0a42084c00f0d0e22a4007866f0d0e05b40f0808d02110786254816d0776003c8bd868d027612bc1098199041a15ac0f88075228e1504146846103c20a4215bc16f1c1a395c6b6853f1c95078614688690a8200242f884db09ba4ccc1ca85ef02de1b3c11f8e0d1cae392c722871103c103be084808d01dd05b6254917b065103be084809301dd0426084816d056e4762194c4a70901003e2f88329001e22ca194c4df09520ca443e917b094e0d421e6c1770e6d0ca626f84a90f5e003c95b871b094e2082113c473256e228485980c1017a0fd427d82270f2216943d485a70aae17da007c5f10922003c194889709d241ea194c00f06521ebc26f887c801b1ec400686f6865312a48bd879f02ee129c39b41338922037426f81c4801f1194007404980921b6c02f87510eba04ca0fcc1ff040a0f340ea8eb8800321a436f80010d9e1ba43ab80af115a365a099c317236a0cf2008ce0103063512007c4a922f6123c2f88451001e1d8470991c30ef20eac42880451a1e372c7588e8b1d3e04c43d8820301a2331a007c1f9095217c43bc848f238645ec27f800f10163782007c48f22f611442f891c3001e20cc6a7400f81aa04cc02285f123860eac314838f04061eec6798dff06be1b7436d86cf0e2e1d44379811f001e004411a832904ce37542a481d503c6376a3ddc133008a1ec40c186f725ea350a27fd17b108d07e68bd879f006a1eec099804508a21ec437b86f309fe3c9479580d706c61b3c40081f91d82075477244ff8f761144254917b0f3e1ec437b80350266035441487bb008a13fc7ce8779076e3e3c979820103f63cec90c8edc89ff080c2fa84ff20be3e441af87bd076e4b22410c8210ec116a64b789ed0b522602461c92f127e48b43518934895317c425488c316e650cc05583210e1a31d466790412342489c8e7880e918712a426f88c30a3a17c42ab93da9077118465b44a9907612a4465837925c523466a481911c09232e465883b11a24adc85e48d1895220ec997815103b9233630e828c919712a441d932f02a2203a43ec0e30e351e663cc8310906f0f8443e44a99076137c95b871b119612a441d87610f2e23340a88836919b1d843cb92b7263e20da254c8cb10764adc26f871b0951232e41d85f11167136c9f2487b885a3eea1c1c383077d20ee43d883b0d0e124426f93be90f722cc41d868d0622001424884df08a2473c0e280e301ba45ec4658d4d1e5221ec6cf483b91861e5c4598005239e0c44924883a919738243d88e3491670be4461866f09be10b48bd883b0d0e0774459880e91432aac5b789aa8d8b17243624437897e10da436c4f9114115662d885588eb704cc3ad424d828e093240ec1fd10d900ee17f803a8e07041c40e464f8b321c0a2f1c2010bc5143e0a68b82827304e4287444b8a3a112a2e8c64f28350f4e2e883d2868719d41a148c996fe0fc45ac48c389b6123c2f891c1112e22f240cd2b305663a9c40c48bda2f6203a2b4c5691eed22d60ba817117dd22ce3208109103922a624893be88bf117c7dd48a5a3f642f244ec5c10b49225e1ba889181d61092447c4650365223655588cd25dd2226913880e910f3c7470d828b1e2921f607093c290f71bdc3758267114d21e67458d77019600223decf8f0f7a3c8243ace091e723ca471a8f7f1ce603d459244c38986264c25f89b487070dc41c18fce84474f2c111484d9222213459b82d7160d21364888a308a9f153c42648738b564e72438d117058921be98e855487670ecc99941bb925606ec494486b959e3182360d191257a33da34ac6950d82371234ac6950306061c6a3465185a608a4328486592b625644a280b5124d21866ab8cdb02ee35aa42fd1170581215689d8eaf1a9a05c4739484d96ca2d7a410c1710e6d1b8637088211b951b860c386e08f6b033406c8d8a851b0a343da48498f5e1e7c0c887968cb326944d18659133d20c64188e94905320a43b0484799ea060c6d4484583fa07dc75b48439fa209e22b0c00505a514ce2998560908306240c28cf2907f0b4c18944c3898613044c346e5827204cc6d443f38dca05c40b78ce480430fcc9138020851b38c4784828d1e6920f60d6830e90771e5c3b08837830e1e7a419c1831c150fce26983f3092d20a63d781830f3d0fce26983f2904306346f846e183263a521f9c6e107e520665ba831087e700841f98fd121790fce01084a707e60de4035880f9ef24e4a405c1831a4100267458d770ff6384c0048e8287e7008425384e510160b947e883f310520082405cfd1170a0fcc405866b00421b3425388191bca0dc42a18723a63a0c421f9c4e50cd6008425383f3101e0efc172882087e70084253880b07e612a417b855489531d843d7818b0f2d0fce335837d1fbe13841f9802120f207b4272800510161b342cc84a90d161c8a254c4a90212190441990de906b26ac4e684bd131520ce25584a725661552414c08d0afe20869ad8dac903b023415b816c90333f448d048179d5620466a481831c09203e36684a72375202e010819f22f11c8e30e87228ff73a3c709828d1d0517963d585e48f7b17d47c541dd8f7a077470481751b750e0e1df85c107860e0c197402189a600823eec1cb03cd008601086e18be2) (ReplayFast.packedGroup 6 0xaa44db431f926224a4154892a85cf16542cd8610856f50844c041638b4218f40b1902e845f177c202822f0f4d0ad68918b30852346bc308425d8bbe111a121c243048209146b242439ace090c723425589d637641218d528217042c114870b0589093e055839707222faa113c5990b26416430540ef81c20f6205ac37906ea184a00dc0ab06be0d4c65a400186a60f3c0004015800a03bc247801b24aa167c31784910cde089c348856f002a016426f84db016a1cfc031812128aa4a4a05ad17b0b32168431e8593099a129c16282f705f218441d886e2802b03bc337801b0c5e089c348856f0e6a16642d085930922123c26f84dd042a02d4308801504ba41ec1798310844f1a34833401b844e006c248848f09be093c40d89c8849f137c113800f139508be12783ea844f0014077822700361244247842d1392018c26e822f09be136c09084210c023eec15c8ff0845f123c248801b01de089c4e484dd095e13341c284df2736013c850882f102a20ac3ff8823100e1934801422789ba0014113801b0922123c26f822f016b27241398809105602d43ff422f89be089c00d8491091e09dc13a882c844f001400d84df0922123c0078255044e08ba12ac825154d089e163800f09be2794259864d044e46643ed8fa51f9a25f4311825192fa0b6c49d422f97422e7c58f88e5154e02d450d4227966a28bc58282210b7209f454c401b89ba00140778561003613341138561003645ec24886870d1a0014266866f085a137c8ec9151277e0abc18891cf10e9089e30992c5085a20642564213848a40f200dc56101de08bc30992c5044e03bc1178f670b8a184c20c85bf27ae006c109909b092219bc24784af09be41ec16382510c861a2c35383110fb60b547d29043202a198c57242518d2220542a1422f8ac21a1c34680ef0a8e006c10985bf0cde0b1c1c284df23b20abc188871b22660c842ac89ac8427137c00289b4803703bc2b0801b0c264b1411380ef00363d9c2e2861308320fb42df821321364f5c248848f08e612bc26f907b22ca1f6c7d2822f04a20c4440d854284a30b5482190150cc62bca117c2c70419006e2b0821301de45943ed8fa50fc21dcc239866f27ae1a1c34685bf0982006c32687a7070a137c8ec939b055e2854188871b22660c842228621089a405200dc4c1058e46643f286d723b20abc00d4227903221ea109c00509be256200dc01b062108368329198833341d416d9387200a1fd4821852b0e41055e0138ada823f45d46a640ef801e137c4aa40df931e0fbc4d04049a5e22bfa007c00f01be49fc28e85f106020c1417b8c6727b6154407780ab007214742f8845118de326463193db198207fc09f808b0aca0fe4024883a81df17c4633811f106e193a06fc4db01be118c077800f0be200147ed811e81df037c8bd819901de003c182800502ae4c7422f8e3882af11cc1c186950be20e4c0ab91870d01066606f917b001e0c1407784c909be38e430e8816830715941fc854e82af066446483f51679037e26d80de823f043c2b984a081bf003c06f8e39060a133445e40df801e0bdc180811f01be060c1bc848f264a137c3eb845f04aa094491984af02ad060e00780ef023e012c26f90370fae467c12a8251154e124439384af08c611842a2815788e6089c32c411f89ba03bc08f848f06e2003c17b8305058e055c98e84a7077d055e447917b041a103208fc4dd001e0c1408f931d094e222208fc00f08ca0c1417b846309be118418080ef04ca0b1c228887b22f612bc2068395023e039485f801d041a124433e815705a5047e09d849d0b0e060c84f89a5134e20344cb83f3023e19342e48fb10d9d060e87f881105ce060c198420d91420fd44d289a710e6268a0f0c5ab2036132a0abc63310e103be2f8800f06ea136c91a405d8b92171c4f0400f801e17c402e8b7306ea12a48e1852103b2510a02ec5f1001e18bc28e8571248e18d431e800500ba212c169405d8be212a4007851d0ae2001426685f1001e4ce41bc923b2866491c03f805d263e03bc21a405d8952003c99c85f1248e14747f2943306f248ec03f84df0e36119431d863d095e042c0f0843500ba1ad40ab41e186f2491c31a91c3106e1f2a0ccc3f91191036e8578241048a360a007c4a9094e003a00bcf151c36378414a8f1c801f003c06d85f1002e137c5e7871a802f003c06d8155265e001400b41339bf634ec0bb8e64813b08bc6f040178952036c0078155265e1a1c8bd84cd0266119426f907b10fa0be423984db16ce10b41c2879508c21c6c00b8321018a13743468547095e027415a83b50bce14e4461829104ce08ba04ec5af058e16a435485590fb627644bd81cf12d1005e0318017063e027432840db81b6129c254415790d2150409d845103e2084c1068199051a21e41ca86cf08c2047a06dc1e101b64adc05480db03c212a495b85f1001e0de499780790af20eec8e1927d0296451c2a08157025e1184999840d0a720ada19ecaab16de2d020f0c00f06f2036c93e8480823f1b9437386f30b06047c3d880f71b75042618b83530679036e26f80db0ef212a206dc4a9094e17c406d800f06f212a48e1877e81df136c8db40db801e1a1c248866f06f20424077800f0d0e12449df80050212003c1bc84910efe036c2a084a90d0e45ec346813b0be2)) (q (ReplayFast.packedGroup 6 0xf3e01d83b909c600141f583ce8b37009c7fd825e87d745ec169875f095e166c0d5c3eb0355166e22c85658fda1b442658aac82db0ee401d8564801305b40044595a15a3a2a2b2cfd10a57001426681dd02a2045401280a510a90ee601d84a70771113e18880b50a850ee69138fd1217a203a1d7cd310aca3d821bac6e10a563d820e6c385252106f68b287eb171106665e18a2103322ca20d3c0e528a9057e39b876102e21eba01dc497007606f418384e502be02d4431854282bf05540de803b05360c1c00282fd06061a2c346868500d62e1421481a5033e069c16082bf02be168c22741a786ea11647a483b908121e4c3cb83af04b20734889403b834e00ea09acd3b1e3a034409a456981961d12234c5950b36182a227c63f21490f3e5e08ba9177e2dec5938b8d27e640b21b5c6310c6e1a4201dc2230075021e0438f16826b3c747148d951e661d14780403b8076125a085cd231bc605dc729403b8216067c0d18155000a1394035837d08d20dac1bc844f00761a44319920308b210247a4403b800a0c2c0de81a5034618e490184090ad217c422c8f47007636347a08f3d1e7e38841028135019a00e41e787c88ad309e4185444f86f200149b9845902323d247b18df11e5e389410282948217042c111c37500d5042e085849683f3178c0fc8ec703f63c4a085c305034a042c6be837d037a088c829825917ce4ccc2f3844f03d50ee65e08ba9177e2e3457a8625164d088e0858223092e0c140d28d7d000a13341c2846927f5042e24b819f0bee06f42718223094612948bd84af09ca0c140d185fb0b7617bc2e68305058e042c20483b90ad23c722f7c6350cda17bc30ac755015117ee30985630bf618522ddc5bb0c421734085c69100d62e1431990a5021518862fb82d28b9b0de403545bb8c7219b42fd85ba879b1e7c1e687ae8b7701ac852810b081204ca1dccba9177e2c9c57a936d1719088e1dc8305034a09640278d7d033e088c2e6859b0b75173612c804f1afa1e2c11143b9a2f6173418284e30bee067c0d2806b08520dac1bc80b50f2e2dec1dc8a1e8bf723f447688951206231c01188388bef001424b45cd833e038c82085c725f616ee31b85ba8b8f16542cd838523c516ee97d86310df601aa1dcc85710c209141dc449f818e127a2d7cead076b0ed473845a9827204f46e3458383ee0804772456b899644ac4d841f9840607e22aacac7095911fe2aa847f08ea2a7a2aaca8708f62a4206fc5bb01bd0c7e18f893c8a27144c721448b9a1e13e46a4445388a639c2043cec9046a34a2042c085010e3372229cf5f02f2381a222c087190d10fe549847515410ed60b88d4a8767488420f41618516239a044c0890a42147c820873f02c20ecc1da80ab064218bc2c986bb073248f422c835313550ed631785930d7610ec2b58c9e87670fcc044435387663332044c353011206c60028aab035b2dbc54441aba79a1afa057c005111902261a9855501121eb405791470d8d02be22c8e931eba050472d8d8f019206e438286e7232222ac1e4823f09de02bc0d884091e8902be72d8e931b1e03240a081b90e0a1b9c8c883c911561c1c3c286fd0de6021c6508c9d1c4603dc3a6811d24be05747aa827d212a19a4229910b0e8222347a787c70cee10fc2454089811206ac8128353011206ac2aa84ef07ce0f248a39327015e3d747498e231eb234b47aa836101ae1d343c380a1279d02be0d582cf139902262aa835301120ed40d681a908b23d747498e231b1e3d140a080c903721c1438386e70f0a1d347aa8409047e02cc22283c91ffe4c749a6910b0bf6379412f4089a04a13bc1e4855506a6273c4e689b90d3a0b3c7ae8e93193a388c6c78141019211540dc8f550e0a0f6c3738f59257a02cc057886d011217322b7c2cf155915ae4e682cd12f115562aa835308763eec21987ad111a1d7c984829d022915562aa820f17a515960c58e94861315cc18445598c9a198490a4555a63a0d4c41e9307135510ee21d8b57097e2e3a22ccaad0596294a1d9c459087210f46f440ed81da0eca001c28b000512a609b84a88aa3039c1d944a98286383a212c4a91d0e35d47468e110e8a3a021d9c3b326590f6622a800c86a70d4c21283d906be13a425686310d6d10961af835307b213a425686310c6e1d7c86d807b00e61fdc21284e307be14e4363853f897612d44da4539a5da3f8a1a9c35f269a0d4c107c20f031206346a6452b8dc23abc0c28e0889ff17049bf44eb85922962274c3850712107a259c0e72341094612889e68963170419783c4895312a406a80c91b0d12a674380cb1ae9118e1338a1c881f19343258a8a87b30d7c20783b507b2101427743d9881e0f643d64461844a0b847d5440f881e0d7a22fca7115422a4c47b8a82881f103c230845f1f751186207840509de06b41868419022642f42aa440f88c20e0c20781190ebd11862078389095a117e21981170ebd103e20783831fce4cb42aa440f881e46842ef84e30aaa044c07d83130c0e4f42222cd2d114e363a21ac64522b50fce6678cc909ea318a1f5c6610cc62ba21ecd2671ffe15521dac1670f59087e1fc84b1043d0d4e1a98f6086bf0d7c868439795fe1a3a1cac419082601fa1c1c07b27c50d7e5e88ead09e63aaa024c56d00910d4e7af84f51d290cc64f5898312e2) (ReplayFast.packedGroup 6 0xf4669283d102fe05ec67243d199f206446d743cb96de2e321e0ce3d02f6370a1d0c36106aa3e4a09ec13d0b5204dc6d1438ba5e6207c1b08f8486c739240b88d16864700d401b8dcc85c70b3c22742df828212a2164cac9284a2a5215ac2c908150aa61ab835d1f0509be1ae8f4a84d71244247807e808701140218d5e84d3396469581771bd5092e1b0835b1e9908ee5f28c548417082c7fd40ad89f202b2106c25901c64b2c88b859a836f4edc278861722a50626072875482db05dc6f641659bce395c0bb8d26815f397c3e08df080af3ab45cb81ce802740342c0826e801707942728057001600142788013092e02bc0b6816509c606242dd8b76831305940058189000a2a8c23f881314c9004e0f2801300af05940058005153d004e33b81650016138c23f8a8714ee2a7425a801300ae0aa20c4c4b9096a2cfa0b2c00b036e00140f28165152206240028a6f22122ad20dbc00b000a0794278849708f6059427281890aca06dc1f78a7314c62cc415a842b0c921fbc7cf84a7089239c20dbc00b03ca11ec27181b709e20e0c08c8565000a125c99681cf9f3e381c6a584a702ee39c20dbc00509e244320c4c00b000a0794278849702d90596272816509c62a141e08a4c82db13241c28167218618c47dd92fb06be4d344074167a4ce045c2198fba82cb0b8c00582d124063f1c81441639e12465c783400b89ca138c0f2800b14ee2a8455184bb0baa05940b38a51059a0bb454f8163153a01bc1d08a9a82c72a8452882cd154612ec0b184ca82cf0594271800b14ee2a8c0f28167153a175455084bb09320bb424d8a9f0cbe01bc54d41678542138c0058a77154617540f28aa10976216442e85ab07ea126454381e10496126c326820d08fa09a4133826b036e198c362905f0e8e0b7a0b2c4e303ca002c53b8a65154212ec24c858a82c71f6c0e78a3a8017002c27181e5150605b40b18a5d07162b2a0b1cacb10fe058c17186610d3a40b43f887ef0fe60e7436b838502ce155421f8a93095e466c27d816515860f2c9cd8a030faa2ada0b6c4e300162b2c22f81e48017138c0f2816d001606242ea86610976447a0c4c4e303ca05b40058189159212ec1e88645097611ec3518ac50b7e196c44088850fc61f843f286d90f361b5c3ef867f09f613f42f18363040a0fdc0db8a050dba4a7c3c48a9500820c8c2af418983ca002c11d8ac5097601bc21b8abf22fa199419b87e1073a059454a400b871e12ec542884f10a619840c48a7f08022a04322847b0f1a13ec27e800b0fa244543e74401897601bc8908a7c831312ec200416d89c6079425d816d0b1e40b43f887ed0fe61d8c36886d7223229a425d85b70311163e539816d03ca12ec21b858b8b1645f211dc2f1152905b60f28a8514c216dc11d8a4d02da477c3ed81cf146d08ee0f28a61097613c4171823b0b1d1006167840083133f2c58d81891f85178e27d867b07da151c90545bb95b22c522c7c4cd284d162e3f1876320150aa652882a91475018632b864500c1118e2318ba08acb12d425c8a62843f0a94548821f14dd14ae2eb849a89af45d420881dc84773ffc8ba823a89330b3c550444f8592297221bc2cf15950fae145870e87bb02a49968e39276601dc03a83d38c26176c2bb43d1959219148a443c3882a16fc1e143cfa6321a5a11dc0a70152451c012807304750f063bd8a36877f3a5469881711cbd0ee66a68f61031e38221d3cd3b1efe06446fd41498c8a19ea082c14902090e362c7843687171dec52342ed96620f448b3421d80fe27242b341e589aa00ea0d8c5e703ca15120b6c2cd149900ee272803a815f059c05741298c721a4a01dc03b155d02be17182d1057e18cc830403b836205b40578a9709c615bc01d821d02520bb411293fc825319848a187ed0da20e2c2dc81290d490e2e5be8a21171e446c0378bbb00462bda10ec66105c6138c0b382290ade10ec10e82ed044a0f742f08273273e06f412d85a50c6618e42d3838b15560d14515868e871729e42ea877d155908768a187f10fda1b448be8b7d16ae2bdc510821d11260b74653416d836205b20dec38d0716135c018416d952e19842b7816d177e04a42dc921309c64f320b6c56f0cc22ab42e481290ed502be057816c83670cdc1e9416d82da2cac5908b29163a130422c90c5225505b60b68bc315ee116486085d509c62df20b6c16d175a2be413e866917222e6c215889f177105b6166812927fe28f20a5d1c5262e0c42094c64d1511026604c93aa817f02a47f18551239a0e9c2df8091077900ee24b84e5155e0014094816d077200ec7e8837d017e052c1b6876d0b160efc295414b877205b409480bf1fa22e147f1809105c6155205fc03b099a12942df81bd079e1b8c5c28afd0b7e138c7e882e3089e06cc1e083711b5a1264014814b017d06ce9569221251e06ca1e7c37d1fa21db42c583c0837b2e147e8803b05c6451c43881b302c618cc31c86668253001401d83b902520f3a0cccc1318a904a60b684cd0b7e12bc7e884e3077200ec8bd82d313320d2c93783b11fc6485c012812907d6285422c82d5202a06643f686d1037915666f88e9502de397a1f5c6610cbe2e9a1e7d17b03570b4c3af416d82da481c1e7816d070a2e141dc84e305c615542b784af279a06ac5d48b8d0ab22efa0d5c5650355))) (q (q (ReplayFast.packedGroup 6 0x8d61529131277107ae1ef8890827b129c05981930016046c8968157016604f40eb84a726b6412c16984ff065a072c19c811d067a07ac6a68f29046a3b6a0f5c4f311a1072e95b871a827b129c255800b26b6040c08d904b01664c5c0c984b105a504767cf8d4b0322381a081c00b023607ac081811d039645d42df813d0615073682085c7261612b4054911726f5072e08e82e703960b4c264917483974c2c3d39174823b038c82583a5190a4c2c20280a8820707ac005811b209644b41aa85bd02064f247dc906106161294316862f023a0f4c223411d801644b4825907b01d60e0c24185df07b617f42bb854504ae072c23e410380160d542de81eb0236412c05981cd04ba0b9c113905309de4c2c8b986af023a051c237810310cd0476829800b08fe047404e41cd80160d540f5811b016641ec0aa81cd095e13241c184db07a90e263248389076a0f1410081fb1d850f5611b81ce878b321c222808319f90ed67308d3502ee37d21c4cd6919b205dc6aa41cd87ae4ebc31881cd095a0e241c14363804e075a1aac2d303d602cc254416da39e05b20f5c11b11fe07ac25380b3032507ae005935b0236412c89680b305f20b4c2de81db065e07ac1e9861083d712ac25383c50be24c9c44683b905b2084c25c84b5130d071e8e7845e8237046c0f584a70166203a08dc1eb094e002c9ad81c709b6046c00f90bd269a3ffc03b826101120b4c2e0832f0e4907ae0598481038e07ac1ef833b81ce14e499641eb83d602cc18982d3067607720f5c1c703d6101499641eb838e177c223883e838f02cc0e384a703d6203a0e6d391039907ae0e3934d03d6071c253800b09de0c4c005888d0bea0d7a0f5c00b038e0c44189934d05a616f409e41c7816612040f5800b09de10b40e384e9083e0ec425641c783d6002c277842d016620fc0e3833b899202a403b8075256e15ec1a882a50796103429e90d883d702cc240800b09de07ac07380a9190a21ea0f5c313001613bc21682e7095a0b4c2de84c907b904f682982f28277103409d813c83c7118c1ea8976838f21ec9da41bb851224a2059d267016504d646689ca81672e5c059411d85e6036c0dd81348167138c2008fd500161a1408b811922f600ac01280f100f2075c05987f7023a136c3a4815f054a2a741e590d922ba0ed208ec4e30d0a04640058fd5080245ec08b802b004a03c403c81d701661fdc097807301fa0c4c27780bd111a0d7c357879503d60cea059c12f00e601e403d83110be216f424185770a5a176c3089315070614cc1e484db0cf608b411f825707ee047411b835506c609b4396872b0e261b9c0f180b3038e35ea08ec5f304da1cb439586f50dce1fec08e43f7846e0fdc212468589c6100426688548d0335b40b88cdc823b04743608d5a89c7499c2718fbb172e132441f467f804e00ac8ac80a48cf714741c491708c3b18744e5466d88a213ba0c1c0af0c9e2d9c0c1843e801f003c010458f8ae2103429e858e8cd303a40d7466785fe0bdc1a541978cb2065c4e042df85be160424585131aee1fec24f8e128cbf05cc1df465b879a13ac057465981422642328c00b06221b247fc917b24b60a942ab8cd08c9f002c4aa46499bba39340bb8d1c8173147405c8fe88c87036c00b4629801650cc312c35112a9188e187875f0d9647ec88b80a9239a18bc0cc908305c5188688b8f67203a02fa30dc6110b51185e07193568893002c16982e30302328c1dd92af0bda219219dc33b1141053e0a7809f053d09460a7829e8217112408540878016094427580868bf726544b9877b12bd17de1ef855085b70c7c19882dd05b625722fac00f12d6279c3bd897c801b3a8c6e58d771c2643fc0068ea4856b02bc15a81328bdf3d6c78c85f51ec5178e01a80391bfd0cd61478ef082e705cc8a68e4282e705cc19a455f9d1e157c72b4485890a49422afc1711a4d0ee679c8de70322349a0cad33b03270ee42f78195032633ca0c0c5e30abe06040c98dba8bdf34c40c88df08bc7397c6f8817b1ec1173e34c8e8e8b774c6c2c545a9957a4f6a2c7c58f21b20a922cdc7f902f2390a2c5c58b1061163e9d38b451d61162e4208d0f031e372a2c0c48b02e2144a2b3c1731b7515967258ddb02ee34622afce091ce605e47b0453d89f24f4c738453583da07bc03c8534830f378474581871e5113f66bb86ed1d050cee19d8879051a13e46ce8f271c6615a478544e38c6218dc31d93688907184c30685df0841084e7948d9f1a9a084c7bf438b81b63c7477282471b15000619d884500023a7486c884c8247129c40740018676173c00081230df21bdc39d905f09060a5c1c5861a800338bc7158d63000238c2241d05f09060e2c7cc41238eb6048c265c7b31e0112a617180ae892317fc7a493b9109911fe829847e88fb11f40f3448f8b2e424223fc6110c26176c9ef400b89be002a23ec56703dd117e71a8f0d1e723ca42b48d9e889f38340b88cf482770d5c1ae8f868013150409d870100121032205c0e508151126224817d031e36ba224cce502f233e221fc7bf02f205f4678440b8312478a0f4c53d03d1100608c811700e64b6a137c28b0cf24b02125c24b04dd09668a3825884ff053c13f43f79c9a05c468e435583ea0804776413d86b60d547c24139827204f21f7c2450e6105b6696816d1cb5) (ReplayFast.packedGroup 6 0xc0c182800b225a412c99d800105660b441d383b9039604740b391cf028621a47048d4d1e52367c7cd80350b1a0804122836120be02c41f7878707920fd43368c6882cf2bbc0ed82d9239e38d414a8e088127129c0818303060a002c896904b2676000415982b905a2060c025932701ba1dc4126819d2602024c1f494130c261c6c0e2889b04b614b429d81b1025e0004005816900620c540b383a70772047471a8e091f363e5c079828b0742115497041838002040c181830505a2473c00585f1225a000415981db0846084a0b3c835097212ec4c940b9955624d44e688d7138d024649789a51342268c46b899c80872aac4e589cd10e6273a01ec5131ce100ae78087b31c51003687b800c8003010c04880010802002c01e86690cbd00060218fd5007a002c1808305080202441698119022e45ec03c802b01fa075c00080b90fee157c2d787490a6219e45558659091502e62648166800310cc012802b005a04bc039807900f60c1417b830104e6105c05d88a110aa16bc25284c90d5e08dc225832d2412114426d848508ce10bc2bb83b30b0e4ec40004091a4ce010e01e800b012244b417f8307060a03a4462871b038a04bc05c8183228e06dc71c8fe3222e09e43e18027239e075c3d2800b228e1f0c1718043064611247b081ad1ebe3d246c88e251d963cbc7ad83b70496033414581fd253d06de048803d01d202e400581830e360c1418382ff209609cc71c91170f860b8c0db85dd23163fc20dbce390b7e073464282270922102a0c1c0b90122002c01e80e90e360c1418382ff225a412c12a81b709c21eac448857909523ee40c141b78216002c896904b09523ee42bd9317076a064c05784af087e073c5b388a10cf20b240db83f909b6087c5a84255807a024418280b905fe09549a284a884ab00f41398091060a02e417f82b4817300f498e80b882db3d847af84f31eb502e6253803d01220c140c94091812202e4091c5590b36159c6e540b9812202662538374812300f41698099263a42fc71c809102d902660918480807b002c01e80990c2e492404c803d001602e48fd80a9222e095c3af8fb9095e0b8c0cc91cd0b8a188c19882b70b72126c3be941880fb01ec03e829e84873edc3594235927e25049e2893c835b3214951930a826b3a746fd816f1cc9046e1218255048209140b78d6e81730264452803c816749242404099807a002c894803d2492120401e8113094e02641818192813300f40898122807b00f408d800b0a1e02e405984dd209646e404c84e1259645d4014802701220d1c09a830b05a605b62648fb7218504d6005904b112244b417c82e90f864c142bc82348237046c25780b309c2002c01e904b0172224426e91b9225a026409a87ab0af22e5c1e681ad039d04d605984e1001600f482580b9112244b404c82f9172e15ec32d411b81661384005803d209602e444884dd237244b404c811b06161eac1698579172e076c09a83cd1fb606b48b98388826b18b431b91830d65046e05984dd001600f482584e107ae0d1c05c88912372026417c8b9722060f441e683b48173002c01e904b225a02cc2ee80b901c6188405440b98166002c01e809909c202e408d830b067241ec8e38382823702cc04c803d09ba002c82580b90bba138417c811b091e111c1138ff10999046e005904b237241ec0a683830f860b8c11b82688173138400580b90616422c19c863720f63eec1c140b980160be436493c905c605b40a6811b20f60b9a01ec311017210041898135238e02cc18986cb09c200f409a80b9045a026416980a9014e1ac431492ae845b0ec420f41ad854a2e1c1e540b9826a128c252803d013202cc18983110d960ba4364848105a61ac43578119022e02e49b4923b0ca106ae06191b3018104d604c9041001600f405984e109ba0c4436582e90d9221548cf855103560e142e3807500e60984095835f03ba19fc0f38134835741042a884ad0236125c31881ab0d060d7c86181ad072500f60598313045a00f4169422d81660c4c19c83110d920ba42ee809909c213741bb822d094a0c7c1d89242845b41042a8822c8673177422382d2863f180c2408dbd063e01e408c431f86ee0d1c80e85a50fba505a116c36d02360e1417383830231046e82084ad0c624da204cc11b01324cec253813d91fe064a04cc0b309ba002c270811b20964c0499d912d094e12ac17c87ab013215e447f813c82af036c3158f9c827b002c8258891237221241528a9d079611ec08e4099a25a0be42f281570f5607bc2ee8099239e1af418f411b8626002c0ab84a7095602cc081808d06221b2c17482d3014e08b463a889c813316f463a80988207499c09140b3823602cc081813d06720d541d243b5854a13ac13486790e3d0d56005904b1f724c5c0e5912d036a15ec8ba8181095e042c1aa8056874b0ce409e81030016046c825912d036a02cc185818105aa129425183a50952038c462871b228e08d482c8579076a14dc88b91cd22e908d611a879f0e6e05e42f743a5830212bc1f691c3015e512c22c885b22610ce609e8103023602cc19c82d3074a4fdc8ba43a58016072c825912d074a12bc0b281cf0af60d521dac37f080e13ba1d2c3d10af604741aac3cd054a19e46a78e7502ee382a19cc00b20964c5c12bd3f705a504f608d88ff0279)) (q (ReplayFast.packedGroup 6 0x451c52d87ab026607bc0a5807d209644b430b80e3060a23140eb85790c2a07e42f489550aae055c00b407d8002000c02182e500ae04cc0a580970f5632140058091062201f4873862481230004001804305ca015c099814b012e296c64284af001606242f48955012202bc1fa840c808700040018097058e015c0059147017608a4021850f225a185c0718305118a075c30a85c51ff608343ec86430469010e05c80bb000602cc16380c306021004005809712aa000c0c485c507620edc25780570b9e04d40218127028e0a2c04a85e704a61da45cc858e812b049c04a8234818702ec0018311029e02ec1888057000208a40018097058e002c8a381350e0247ec30a85c50416096408d82348173000c000914708c202e205dc001000602cc16382e105f20ac417b80b90802025c00191cd0b8a12bc02b800b0e02030c13382348173025c0598003058e12bc00580bb024e0472059c003058e000409982d505c2025c257800b024e02ca04bc10b00ae000404b81650216015c0018001001602e41c0816701ca445c7d141678016015c08580030302143c924831282cb000c02b810b000249c43d6410b8002042c17280570006296c099814b02ca42fc1828573004a04540ee41658002000c08582e500ae296c11487ab03de002c8a381650c2e038c46281c682cb0c448fd8fe3004a438c0ee414b8bba16fc2a88d370c2104ce8ba80a91c7204868fd83108217002c000800300ae135c05c85f702420e042aa82f901ef10040ee40bb8b7e177c69b87a6817321ec2774057800623fc02b40af8172272a02bc00300ae229439140578002000c159931d25ca42f2001c0570c7a000c00085a105860b1417c809397e6318c0b88c4a80af015c0018001001602bc05d912d01ee413c894809281ef02ec5cb800b00ae000416880bb06060c141638003015e08a4896813302ca02744aa80f7044a296c16281270c7e0a04892810b095e051c1458cf51c1a05dc6d4414792e225bc2e4849a821706f425640f783ce1c64144856481870a944f289e71276195c29540bb8006000405780570176413c1a582bf0c6618e414090db21c60c2205dc00b00ae000400180af090202ec180894f018615cc08c40c389023f5442a917b0b5e157c150823f044a0b14319863921b601ec07b923507be030a07bc1430b02384c01e8e9d01ee0faa061c06500f6052c1cd81d28177000c057848124920c42057c0030002002c057912d05f20bfc8e5819c815f000402b80030cbe002c172812705c20b5416382d105ee165489d8955032a2e542d5843512b5025e172916281270c2c042c0e904f1015e02b85f10006000400591ff05ca18e4339916314b608a4162859704560214049904b225a0c1418191b903ae051c11b83888127000402b800314b60b948ff8639058a165c33891630ce617740b38093060209fc30640939faa000c000822903de002c2af917b0b5e253c04987690516132a049c96d08f62592042c0c3012e1ca405d4057810a000c000800b02d2015c334814d022a41ec140848f0585015e0c18001000602148e5800b02d244b48279129209606d408581ab057e0b0404986330c7218fc140859d0b4608ac13b90610686231438d81c508e201940188341261612bc2bb80af0266015c21b843f0cf2189a0d5c00300020bfc00591cb225a06760eb8248830705a45cb800b010a000c0008169209646e48278181095e067415f863320c2060c05781cf0266126421b847b0c4d06760018085000205a400584ef2096472c896904f03ce0bfc0ce85df04ba41842de83db0c5a505c306419d801613bc0b482ff0f4e000c04284cd0301060e2b780ae82d3000c042865e824f049c32e866313d5049e4b6865712e104760ca895b12920bb44ac4095812a0b744ad40b3832a25444ad89590b6a191c8a74095925225c4295896e810b000c000800b010a08a4059904b225a0c1418181d7024e051c2ae813302ca027416c8169009603741f1871b030645cc9dd80ef09de1784112825b012a184c563811c8307012c001809d000208a42f883e107ce123c5b39413058a036431c9435047e155413684af0e5a073c46f8361265638ba0b4c22908c2079c3dc80db0375051e0a6811520f60a040b4412795de051c24793a5024d047696b837e8167000c059811c82d3123c162411d858e00041688085023a12bc001822900160c4413a827309023f548bd85af03ce05a40d5818309de157c32a846b032a19e42988609033a0b7c2c090fe833b27344e782ed1335065649e89eb0a5627a20c1c65326d105a6001848109b645ec2d7800b046d021600082d10be2000c00582e1055e0bd417c82f7023a128c0b38fd50abe1654100818309de06ac0b486750a6a0654721808509f9065622786810ad2392c0b88d1883071e9c26641698ca619020b3c003090104760018854820730745d24003894e000a058c0eb1fd9024e89690550615000e00181950006083c1d74003894e040c18280010566024c98083e9033a0ae412d81d50792002c06e871b049a1dc4993830326760b441d383b9023a0b648e78d4d1c6a3e6c7cb80d30005024e049810306060c14005912d20964cec00082b305a202c43d5857902ce05a48e78797054a0ee408e86791f4105a6005904b09c222420b3c00b209613748dc40b18206) (ReplayFast.packedGroup 6 0x399c02b80b300a2013c02680550a3a332c63d8cb307fe02e2025c09300aa02ac190870d01d2012c08e9271049d047602b851d118222fc2a588ba80e3014402680570166399c0468c93009e147446088bf020611dc658404b80960144038805501560c843868057016632f46038391229622c2049c05518ea024a06fc057023a4f6a049c0df0a12024a08ec0570a3a153c5ae8ac116c5037e049805501560c8438680572082133c1fd922701bd040e02b851d1685020605580e9026a015c04040e980aa333a049c0550126047402a8517082a107402a904101bf46840814093812603a402a80df0226410208ed2672081037e02a80570a3a15c4667925b01bd03a602a859f0b26147c074935881bf2d245b484bf17450366733805701660144026851d11ea243c48b8ac11925015602a80570001025e06c8c71040231ca02ac5050a060152049c05701560c8492b8081a7b601e602b851d168a01e202ac4c70a0e0152031c303060a020202ac4a700aa047420084a700c501e602b851d1725018e0a58055894e024c02b85990b42018c9248081189e039498f88cf00f601e4113805505ee098a040c0570b32164c28e86110ae2308a031c14f094e168431e80df071e018c04084f100ae02ac19085990b261474308857116e60a9492d821117960ff404b8047121a315c63e409780ae14742cc85930c2215c45b98097015600e402f876f080633020a7c0570b32164c28e8e390c22134c26a8571042a2dcc02b82a50a3a276c4f289b111a6274a0a3c2cb0eb1050e1c88cc0826b10e4664411b8872148a057c0af015503a691e9040802b123400a40df85a60bdc16240d983ee07d464040af8872110c60d40978116316c06c8c50811b02ac45b88d5064a23ba043c0df192a3172040c0ab06b60d7465c4063a5024a0a02bc0af00c6015c0aa8081001641ea040c06300ae0554057808101d20232040c0af00c6015c04b80810b32164c308805700c602bc31a85a10c7a1474290862f00160764896871b28121e4c06e869105fa439415e9343010d025e0aa80e3011b002c0e2408180c6015c05780150446018c057801500ae18d431780810b9a1a42040c59900ae164c03180af060a184400a851d0a3e4fbc290868d245e2dcc47c8aba80af018c8bd80570236321404b800b00c602bc04080150132052a040d05d0c6a18bc040869100c602bc0558321026a02342538fd10afd04d60a591470d6a18d42cc814309dd02060408097a2f6018a040c00b20ba018c92980af0c76025c23280150f42052c04084a70e6502060318379015e18d42cc85930c5e49c48b7867d0d6a1844a1991a101021dd204bc063015e02ac19085990b2614741be94090c22025c3868fff2081025e31a85991c72161427784a70d9a0bdc0a5406398ca492431a862f0d26025c09a807700c603ac58b90b4826b02bc31a862f0d26002c9ab4097812e015e08180572081025e04b8c850235025e253814b24a218bc31a86930d1e02bc2d0863d026a137426f82f5058a025a09ac14b0dc618d42cc813502870bd436641358a3a147c96980af007613bc8a3807081bf050c0a08c528187330c62e40af8186037c057411b894e1b8a06fc0df01560c8408d85030a121c34938873e8237046c2d080df0c7a0b0c31786350d260bd416241218a4e24da08dc0c30236023493c862f0c6a1a3c2cc8593263a1844a1990bc81bf18bc09a86350a061a4c924862f026a18d428186930242030c0a583010242030c0a586350c5e04d4281868f0a0a037c2cc85930c220b4ca198146829706646098c3902f230320a3d30d015104d609080c30f45048606f84a700ad046e31a85990a3a18bc34785170d260ddc60b84b303e643a206fc0c3015f037c0578503023504765f2823b17ba05f461c411b8dc618bc31a827a815f02bc5ee8c5f02fe30e206fc0c3094e037a085c4f101eb13640f240df820618d4317922702261a4a061c50b0c5e18d434980df0a0e143418180c31bfa13442699301060e4cec63a80ab064216642d085930c220bf41718c9b04be0d4c0f18c8281bf168431e830305fa0af2061c59f0c76284205dcaab16de423204fc01f013d02e629788f2816701a4033901c815f22d4623818b17b5027e0328114812f201465440919cca3a740b88d3a810b3ddc27c8f7c8103037c30e40438bfe462200bc76905160cd2001c3610551000600180170c7a1684000804305864d342cc8593263a147485e807500ee15dc30785a880af02ac1908fff269a1c32021c0170006168431e800100860b1417b85990b264104642861a80870acc98e88ff024242f200bc0010006015c02180170c3e02043199083012102069b782c30b3a08ac88b818925964b92021c01705a2000200bc0030802005c02b8001209e472c04b80030016451c1508043076e0ec404f88690246178c896861701c64b2c462871b038a02140f3809501020a34229812f0f6a0d8436d86ff0e92255439b879f01ea057204fc003002e015c000809f01ca217c17f8122813f025c001804307760ec400b80570016123c14886130bb6048c825912d0aed02562c183c6812345d403ec0a91c724b92021c4cd012d005e02180970006000400582e5002e143c208809f07520eec9cb814b00aa0944188401780ae000402182e50452000c04b8c850016)))) (q (q (q (ReplayFast.packedGroup 6 0x19340a340bf85d6250a05ec4d3000102ee17582e5128902e617b82ff0ebe199c046c08d1c71023e239814880e3101402785bf070a485c038808f09b61f4a059c00b131102be8288aba81572bec4e486108153184c9678312814f140c0014025804a2522052c3cf0625000e2638002814716ec091409f930227a47eb89b4812f19940d940038a0a000a049c2fb06020af2048c51b04421f3200dc01b0861023600d81888117006c082408780361852040c01b017d01f600d80ec80e3006c117406380364f42029c01b00a5015e00d80ee80a3006c7f8404f80364c4a026c01b23a1012e00d8ff88087006c051404180360aea01fc01b0b49000e2628002804b25344a989430082249a006c5970b3a182a001c4d30005002616789588007000c004810b099e0032001c009094e010c00140098216000c253800909a200940268122804b1344267810b095e043401f808713cd0026085802512aa00241b9832d0052029c2404043a3da1a5c3098301014900fe0408056804b016c1b98dbd0659000e26984f101ea133c0218003001b1344006402380fa27aa006c4a7095e008c012827320a6184c2d38547011600343f4803f0efa0bb42c48997130a17444ce403f932226cc45189d4804b0bcc0258025058e00fc0b94025804a0adc1768997125e40044ba404b93da018c4ca402580a227aa011c4a7095e009402782d505c2255c02582c705ee008a012c41102e604640398117004a02f4230841100e2256c226809080e304640398117004a02f4230841105aa0efc17b89570047256c01185db0c22169c21a89588047027c01180710fd901f64db84771389012e03e858a8087133c021804b09a2022e4da89ed134a264c4eb898106f617541c6404b8006010c26884a7011a022c01189ec8087000c25784a709a2129404b82e305a602942a3800d128e006c2b18547081e16dc02589490d5617543f187db0126086c021830f05aa14a2052c05b0c2638e41a5409f8a52410c2eb8938801b0b3c006409789a2129c2578947011a022c16789490b6e103c35580630fb63e94226829881270dec2db869b11324d8c28c89d0811b158c1a2930300b6184c31983011c72199c15f408b84e608942f082e10c26096c1148a2a80c716dc4db89d9134e4594050832506f62d3202ac4f103c9000e02a80630006022c26a84d313cd022e08684af09aa133c2688087854a27944d8898f137e021c844400380c601540018056810f1f6c7d287e10ee63f14816899680f3270481689a280af135425384d3099e134403c899513d627144d38057136d01e62e484af0232045c9248073004a02940af85af02e6157c29882650cf227a403c81e080c70154001805ba4921a5a02bc47707e23e6202ac64f0006129c004c3511c721202001c0090006133c26984a709aa12bc2a38119022e01cc01280a500b605cc02b805500c6415a040c5471faa046408b807b00e600b40128347014a016c25384af02e6018c02b93dd032d000e26a8009094e000c08c811700e6009405282d30cbd000e26884cf09e2129c33b8fd50232045c924807b00e600b40128347017a029407e812f0cbe000c17b91610ae5000e2c3849d234a10bc2af85af0b2a0b6400191a7055a43da03cc99107e2268a038c6d122f9018e3f686d10ad6256202dc9eb132a27b44e28619136d015e15289bf13ca26c430c898e80ab195c33089c080a325fc4f489b3200224f2026c2c7094e12bc026404f82661202026c12712b6120409982d500ae0144361400980120ca2013c633025100262e18008804726944e1893f12de008c4ef400989e2135426784d10012129c091400d932a01344db40099c720154253916f0a8e12bc05480a7009e01dc03a8029004e0d1c92c8ffb0aea46342f3800d05ea002202bc987131e264c142895e801b127409c8541001a255409d870124622e5406d81fb0241015600d937680a31fc43f687630da22c6c4f2839f1349013e0959261025901364ec88a313d9012e3f887ed0f3a1b6436880391f5226ec4e886d3133900e64d687eb1369007e28681ea803b21bc3af401b80aa03a400e801b18ea473a00ec01d0036015405583210e1a145420a8080803b03a400d80ab0b32164c00f8515003a182c0a180de803f015400d859f20824bdc966850d00c6064a00ec0570a3a15c400d851506f2089a00dc05701560c8428e8521003a019c02780510166006c5e48c611212075c626401b803a027c00e806500d2006c02a8057094202e405780c309ea236200ec01d00aa02ac190870d0732039c0d0401d803603a400e80570a3a02ec25c801e803b03a400e801b00ae125c95b9137007231840258cbd09b61e3a025c05701560e4427b833c8073015ca23401f896a040a00ec0550036015c28e801d07e602ea00ec01d00aa21aa00ec0550036015c05583210a3a147c2b8801d071e1c3420984b7182e5144613834907e6021c04b8aab16de2e2c5b58cb7062e220c19b808b25b2317200ec055003631d41f9843b01d1006e049804b0a12015c0598051009a13c402a80ab0c5e399c05c801b082a01c40468c93003a12f419293af1225007600f801d00ae2384474854b11b5006e05c805701660144027804d015618d42cc80d907fa006c03c9263087232c43bb401b8036016c0558039198a30d408d8cb48173) (ReplayFast.packedGroup 6 0x13c404c8f5f00be38940568df1026201141ab8455024e042409480eb01be3d4c095838f23521d443c180010cee121a095c0eb0842002c825412787da02647af80ad1be24e6421e84411ec20eac11940338066364404c8f5f00be38940568df1079204741ed83d91ead042601a80e722bd037e1b780de8067038c04c81091eae00cc0b684a71cbe451c0938d3081bf07c4068815300fd00ce04c8f5f00be389427880ad07c204a40d2919f01be34c41b78377273200ca094c0ad0145042608480e2824f02b40bb8df08213026409390b9015a37c497387710211049e99380c281c702b40938451025200ec04280e2825302b41ba80a70075049e04c8f5f00be38940568df101e60474934811d01323d7c02f8e25015a37c4079843d1ec2122404294248247185c2538108823b02647af80ad06c20d741b281271eb63d4c7b1933d075a0eac0c9409981320474056808506e9047604c8511015a038e09e8180813302640568df10246397c0c087c101c6002c08e412381320554056819f1706048a04cc1291cbe02b404c41299d2a02b40b78df08187397c0568df101860602090cf631fde3bd2067c6cf0de61cf2056cb9724ce45ec74a8e5f0cbe05d47b08c851d2a05d47b0800300be38947af8f5b2172048405640c9819e032469841098f82397a061cc850f81017e08480c300bd048e25381928213017c0d1913f1be2397c0c087c101c622e2068cf2f03fa04a4765405f9faa02640914033826e11547a98f6306b200cc02280d11e3204b419587530e9e1d2c3ab8109115a14b4297855307923bd4095805e825b01147b18f5308aa04dc0688f1908e60d64019812d0eae1e0424393b90ab61b3c06783071d2904b60688f1906b200cc08488ad0a5a14bc2a5854d07923bd48af812ba51a031c6c840d186b200cc06882030db61b3c8af87510eae0cac2a58108819303248a38d9082533cbc0fb81d51de9049e1ab835d1eae0c647a9412188a200ea08ec5110e3500c60b58030823702341ef822c822b26049f38b32820b137c495407b9faa45ec08c811708e201ec87640ab850636cc1e04075814e145a036c06d0bb6041403a80aa80db176c20d806c822703d4309851704ee09d407440bf84ee03ba025c04b21c502ae05f80aa821b02fc1354105817e0872081c0bf0aa903ee05f8396811302fc04440f9817e0e5207ac0bf038503c605f88ea81df02fc57f40ed817e2bea04dc0bf013503a605f8a2681cb02fc4e440db817e2492018c0bf006101fe05f807e81b302fc2a140c59c66384c27c8e30817f002c40140a381460dd201dc03b129d00fe2ee803e8177386478384551e1502be9f580ae8153172c9c240a5972a279204ec4551f2102561a691bd0d1d021e0058956810b141c05340838bda1c72039c0851d39018e00d806280e33f7c000405b80e213ba016c05b1d16036470d80871e4e04dc00580bf00e637840a6850f035e41ec69080dd1e4a362c1b080831e320c0c17c8f151e3a221c99d81151ca200b4078849f11ce09bc1e483330dee3cac99480950411020e02d8e8b017e002c0398de1035e143c690817d266e3942039c0731e32020c0c78d208107016c74580731e32038c85e80da80e7016c74580d91c3603cc01a800b017e44b40438f2706060be478a8f1d110e09bc0b088071e561be437b873b103a3b0405d80730152016c745830305f203644438e1b01e63c5478e81610df21cec40e8ec1021a34840628f250106362c993809c8107016c74580d91c3603cc78a8f1d02c21bdc3758083018e02944538ee5047e081a062c05b1d160c0c06c82f9110e3c5470d80f31e3a058437c873b103a3b0437b80871e4e00d409b804506c2034c82f81d5012902ee375800b00b63a2c05f904b225a036470d80871e4e04dc022907b038a4a9c79280c501ba34841b08d8b20be020c60a88a7012a3c8c11f81c903d1021e02d8e8b001602fc0aa80871e520714071917b094e0272043c05b1d16055400580bf038a038c690817f03220394728405b80b603a4728405b80b63c9c0ad917b0ec9016e0da80bb00b6129c2ca405b8176002c05f80e91ca21d9489f8e1b0002321479280ad08a21154791847300b603b40438073023103b629b83e5237903a625380ba81cf19dc00040e5a44e378206fc3e100ad036605f88c501b2030c071809c81b705e472840d981f24722061c1010336449205fc0d90186000c05f40d98186140c05f40c38a0e030c5cb8de08187030c728817b1e51030e99d8de10a0e3ca40c888ff1a4102fe74580bb9e5206d40c3818d02ea062c78c8e511a42044c07d800b0f3102a61b18fe280d303cc8d693a280cb140470340558c12145a026c4bd0d5901266de8348805300a426c8055005313142df8415009a507c032851701c600a40e08048809b019401484150b7e123424a8385283e131418d8049244612b402680e50e0602a2033c66b00de422a032c4c508ad00a601481c320d6105423484c5078601940338069034d00a68358415098a145c2498469078616fc1de832f005242fa052c28f06ce4aaa037c0bd09a6137405f80bb05f60bdc17582e905ca0bfc16a80a506fa3f440378426814b001405287e92172253a037c00504fa1fa48f28743200a1b643f380c3098613840378024818700e406c80c313ad03663f589588187)) (q (ReplayFast.packedGroup 6 0x1403e4011866e0042042c1851d5900f6253803c807700ec900404b807647fa000c4d300021b3201dc04b0ce6134c01d404b89e200063358000806f1a24025401b803600da006c01b0019002600d80088103006c052407d8036027a03dc01b093101d600d87e880d7006c2614069803628a2033c01b1385018e00d893e80c3006c4b7405f803627a202dc01b1369016600d89ec80af006c4c040558036277a028c01b13c9013600d89588093006c26640478036264a022c01b13ad0106512801b803601a201fc4bb0d5100460088ea48037135400d4025899e02ca00dc025098e006c4a340258ffa131c2e083850486133c5818025269a42f447f83fb00e900e64ad80390982252a01cc061010d005e00b896a806f14fc4a74035801625a200ec03722f6007401a801f101d0076001801d0216000200ec277222e38e47f183870b7e00fc00e82f7263a00d400f8037007202ac139800302060b6a01cc151263d007601b803504ea007c00e815101ca03c41b8837908d200e40228e38807300dc00f8035003a489c36a4037806a09d4001801f0002042c28b8607082a4cb430080ed006e007c00e836d0602056408084ab00c500de00f8003000200d428b810b082a4cb42699267022e1b5407e80ff05ee12b42d182c5003617ea01ac003010a0002014c4af09aa117401484c2804f03d4267829d0536009c07692cf00e9009e14e80ed022500969ad838526b1006e1c7801b036a009400d81b5004e203a018c35f0a2e253a013c01b036a499c42a40259ffe03da00dc01b097e002c4a5401b81420e3c08f8eae801b0b4c02b4005804a006c2b1854727ce3f7c00280270d3e00344eb896f127e277c2d985d301220dec27089a4804b016400285f1004a003408a401b8bba000c7b3801b01ea429c17e80030c261a5c05a92b509ce01aa012d3e71286006c07a93e7129e00c411090a705aa001413e8025132608644c64025a7ce088485382d51fbe000c00287a70b7e426c4ac82cd09ba0092018c01b01ea429c16a85dd27ce3f7c002894f125a24fc49489370c9616c413e94370436014200dc0350062429c16a93e700b23f7c00284c3003625bc494895f12ba258c34d83a3044216dc02687db0bb213844b0401b800a01649f390a705aa00c401a84c3004e09f48f290050fce00e400d864d12b1006e261801a806b4f9c02c80050fd100c62ee8059000616fc7b386110ada106406c85610625009613e82a70e861b640124027a7ce016400280351301006e4a1894512b209f40a3400da7ce016401a400380ce002c13a801b0006007c13b800d0061000e013801f04ee09d400680030ef100c6001805a8013002c004402b8616007c1864027804e45ec015801f003900ae015801f101e0bdc00f8277001a1c8c71c805f0bfe0dac7dd402b804e09d40068151017e00ac1b58469244e12b2013c01f001a1a5c304835f04ee09d4001801b0075000e074800300aa1a5a006c27701b215b4013800d08d20a7417d8301006e48ac15e82c10c6618e431f810701f642940184037860201f2013c29d0602006c13a8005003e03b407880f9099a022200dc27504ee0014337810d00360c0417d80d9053a15b407d92fd0c66009c1b4887700660b8c15f85ad21dd009e337827704ea043400d829d01f618cc13980d9067e001c2b682fb060208e42678451000a007c00682bd004e00dc01e80732172512c5c082a305ba041201bc677081211647a08e911e863b247798f470282035c01b81ff008e4dd2013c4a72492007200dc27504ee0434139801f0d2e4c0c2ff860500820124186869727be009c11c807b0572006c0e880da80f71584186404984ea09dc08686970bfe4c0c984866f00be136c00f807b0901010613a8277021a1a5c30280ef0bfe0124092804104ee09d4086869701de4c2402487a1179a17fc05c404984ea09dc086869701de4c0c2b6801f08da056426d804880fb001402b40458b7e0ef200fc00b060a0114004801e80d30014000402b813603c434b4017802e00aa022c005008a000202fd1170101015e1718032808b011426381c1060a011408c902722ea064a022c1bf00120c1401940358d421fa416980338066007c0648e94803f00cc01a8d91019a031c0658f5b1a623c6428680451ec2015c19d8591003e1ae4214904a80af180403e4045811a180408d4035a28e00cc69880d31eb606941f0850d2096015a019c03301463cba019c0ad013201a40718f5f08ea00cc7ad836100be38946f880f3026200d4022829301a2033a034c05f1c4a02b46f880f3026201a408840a381c6026401990b909e202b46f8800b024605b2034c0991ebe017c71280331eb60d840568df1026200d402286ef20be028c797806903ee08147658ef51ec6072492c40a380be389402280ad1be200d409880991ebe00cc7ad83610dde417c05184551eae114407190b9060e00b410181f50241028e02f8e25015a37c409880f301323d7c07184f100663d6c1b080010cee1c542434033815a028c07184f10066049c06f8f5706d202647af805f1c4a02b46f880f3026203ac210838f0162114423c910b068e3d4c18a83270e961bc408840b181c613c406f8f57016203ac09380991ebe017c71280ad1be204c4022811d018604240cf93571e5e08041028f190c123d8a06fc03301c6) (ReplayFast.packedGroup 5 0x1eac00a80070d9a17a49fa90a7053a0a6c483801d005a0e2c012807f01ba038403982411e163c2427c8e82804b01dc00580c0803b18cc2f4859d0f56134c00180930066295c087801f246a2e0416b8072802f005400384dd0cd61b342f4859d27ea1eac2699197253a0d3c8de8095005e1a5c319934f0716007c001809300e60d7c0198a57054600f200ac4d31949001e2698ca5000e19ac9fa87ab002a005c009854900820bc450b401780d20bc450c401387ea025c00986d2802b19ac9fa86cd0bd227d2007d0d51ee1001e33593f5214e139449d4003803a002c00182c7129e0134003800f0b56005400b87b70da200fa00bc00313c2017402685ab04ca17e42a489d8802b039c043804d058e000c4a78007001e16ac1808265002e1f8c3ed87a91f4a15f405790510a8e26f400a8696802f01342d5894f058e00fa007cabb13ce41443f686d1233226c2003c04d000e16ac2d889d2800f001c026894f04ca0b1c4aa803f0fc61f6c3d48fa5015215f480f93eb1292151c22d400792b6000e073807109ca0bdc3d58265058e001c001804b127a25b44ee823112fd001e04384e505ee1eac1808025001e0c740038016804b1a5c10b8bcf04f1008e005850b22f10016014867709e217c4002801d01ea00b40538eaf01aa009c79c8201027e45fc0dc87db0e0e1c247d287390e5e0a5c136904912b500062678001004600ec2688949004a13444a484cf0046000401d90890fb63e9401884d316622712018c4bd0c8a2eac269895a804b26a4322838f00d62eac26989b6800300ec26884cf00ce2524022800100b21a7428c902d0fda191c3f7879b073a195c030805b08564e0472a82870f89008e01d8023008e16fc20a84cf283e13440338321129201140008059205a1fc436c879d0c8e1d9c02a85db2422151c9b340238076009401884d11292133c26989c5004626dc215801d03e641ac2ed8547047a2782018c02509a62652012c4d10062252444587db1f4a40b401240319292175432b84150b7e133ca0f86bf0fe21b643ce8321098a01442ea86570d7e1fbc3cd87730062015c26088ae80af26f446989ba806310542df806d284607042a3808f0061014632289a9135a16c43b38525285626ba01dc05f09a6133c26889eb007601e43f686d12152275201dc2cf00bd006e13880b70105000601d87ab00c2006c36c808900a200040318055267e011201dc089000201bc040802c8037006c269894e8037006c3a180750002018c02b909500c1006e044805100360fd401d894880371e4400d84fb00b611d426e8066803713c400d40018bd600047ef807c80030bbc00040898096))) (q (q (ReplayFast.packedGroup 4 0x3c2c22a8e19129205140d481a31bb6392c0b78e82802b003c00983370cd61b342f48a368027004433593f50f56241c00b800f002a001c26e86cd0bd2004c00c8f711e0e0904123802d1b32493c27680291cd635140b88ea48033004433593f50f56241c00b800f002a001c26e86cd0bd216748cb929d237a02541c58697003218cc00f80930a9201cc56e82d71631004e1fa80130a9200d40ef8162802f00440078015000e137433586cd0bd24fd485387ab120e005c23a8f7d1e16077c1238adf1b3a0cdc94e8f94802f004433593f50f56241c00780070d9a17a4853801d002e0cdc5b6401d802219ac9fa87ab120e005400384dd0d9a17a42ce90a7232e4a748de809507161a5c319801f15ce024c03982d7163d005e78381df0555004626e800f000e19ac9fa87ab09a6008c00b868b053607b400e838b09da1b342f480230f560d3436685e900a613940088948803b134c26e8023002e19ac9fa829b214e134c42140178056000c188400f89ba003c3d590a7004213944ed400f802e001c26e866b0d9a17a49fa87ab003a00940168907071600a41888689004e022c120800e805306948b940278d12022c48380ba804b19ac00a84dd0d9a17a42699237003e000c019802b0d1200dc04590f7018a019404284f90139007634b866b0d1e) (ReplayFast.packedGroup 3 0x1344a8864b000e25149ff8942800f01344a8864b0b62001c4a491d50cc6250a003c94f009a254485487db1f4a005425d82250036005c0078007128e02840248d4c802f4fac26d894c802b249c026894320921fb436891991295004e026864d129500460048032800b001432740018002193a007c04f0c9d001e021864e800702f417290a709ba001c0018021001d000e853800309ba001c007c00b137d000e005866b27ea1eac0018907000e137436685e909a6253c4a489bd126625941fa81df0716424c7844003800e1374269800300f600ca003c011001e001c26e866b0d9a17a49fa87ab120e004c19b801503be)) (q (ReplayFast.packedGroup 1 0x2002c95b002600441638009009a000c00291fd0fb63e94003804d0006001433188268013133c0014007a7d62592001c00700060032003c95b0012) (ReplayFast.packedGroup 0 0x5800309a6013400180050072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26761 : (runProg 6 (evenMask 217) (s26761,get4 s26761 0) p26761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h26 h64 h78 h86 h90 h91 h96 h106 h109 h111 h114 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s26761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4058 u15 15) u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R (R Z5205 u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2055,Z6058,Z2055,Z2055⟩,⟨Z2895,(R (R Z7157 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z175,(R (R Z4309 u26 26) u90 90),Z175,Z175⟩,⟨(R u121 Z1280 121),(R (R Z5370 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6450,Z2255,Z2255⟩,⟨Z3086,Z7418,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z424 65),Z4668,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1643 96),(R Z5501 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2480 u64 64),Z6777,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3455,(R (R Z7604 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u14 Z662 14),(R Z4977 u15 15),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u117 Z1900 117),(R Z5740 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),Z6967,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,(R (R Z7796 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4101 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z5296,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2078,(R (R Z6166 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u57 Z2921 57),Z7248,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u22 (R u14 Z248 14) 22),(R Z4366 u91 91),(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,⟨Z1447,(R (R Z5388 u26 26) u90 90),Z1447,Z1447⟩,⟨(R Z2294 u106 106),Z6555,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3158,Z7468,Z3158,Z3158⟩⟩,⟨⟨Z517,Z4705,Z517,Z517⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6828 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3533,(R (R Z7666 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z736,(R Z5008 u15 15),Z736,Z736⟩,⟨Z1949,(R Z5785 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2748 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3784,(R (R Z7851 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4254 u26 26) u90 90) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R (R Z5322 u26 26) u90 90) u91 91),Z1134,Z1134⟩,⟨Z2151,Z6266,Z2151,Z2151⟩,⟨(R (R u121 Z2945 121) u125 125),Z7303,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z332,Z4504,Z332,Z332⟩,⟨(R Z1497 u125 125),(R (R Z5412 u26 26) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u14 Z2367 14),(R (R Z6670 u64 64) u128 128),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3233 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4936 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1802,(R Z5665 u106 106),Z1802,Z1802⟩,⟨Z2661,Z6861,Z2661,Z2661⟩,⟨Z3593,Z7735,Z3593,Z3593⟩⟩,⟨⟨(R u96 Z803 96),(R Z5026 u15 15),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1973,Z5849,Z1973,Z1973⟩,⟨(R u117 Z2787 117),Z7072,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4286 u26 26) u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1180,(R (R Z5352 u26 26) u90 90),Z1180,Z1180⟩,⟨(R u111 Z2220 111),Z6342,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3011 57),Z7365,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4572 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1581 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6733,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3355,Z7574,Z3355,Z3355⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4955 u15 15) u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u4 Z1836 4),(R Z5697 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,Z6910,Z2692,Z2692⟩,⟨Z3674,(R (R Z7765 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨Z938,(R Z5050 u15 15),Z938,Z938⟩,⟨(R u111 Z2012 111),Z5978,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2836 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4068 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R Z5215 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2062,(R (R Z6098 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2904,(R (R Z7169 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z188 1),(R Z4325 u91 91),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1346,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1346,Z1346⟩,⟨Z2267,Z6466,Z2267,Z2267⟩,⟨Z3093,Z7430,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z431 65),(R Z4676 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1653 96),Z5521,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 Z2485 111),Z6784,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3472,(R (R Z7622 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z666 14),(R Z4993 u15 15),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5768 u106 106) u114 114),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2729 53),Z6978,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3756,Z7804,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4113 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5305,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R (R Z7264 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4399 u114 114),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1470,(R (R Z5399 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z6598 u64 64) u128 128),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3182 u64 64),Z7475,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4922 u15 15) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1735,Z5570,Z1735,Z1735⟩,⟨Z2583,Z6839,Z2583,Z2583⟩,⟨Z3540,(R (R Z7684 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z5012 u15 15) u106 106),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1959,Z5798,Z1959,Z1959⟩,⟨(R u53 Z2754 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4265 u26 26) u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,(R (R (R Z5326 u26 26) u90 90) u91 91),Z1151,Z1151⟩,⟨Z2159,Z6286,Z2159,Z2159⟩,⟨(R u57 Z2949 57),Z7327,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4529 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u22 (R u14 Z1508 14) 22),(R (R Z5416 u26 26) u90 90),(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,⟨(R u109 Z2382 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u111 Z3256 111),Z7522,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4941 u15 15) u26 26) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1814,(R Z5669 u106 106),Z1814,Z1814⟩,⟨Z2667,(R (R Z6873 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3611,(R (R Z7740 u64 64) u128 128),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R Z5037 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5859 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2808 53),Z7078,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u22 Z1195 22),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u111 Z2228 111),Z6366,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3015 57),(R (R Z7376 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4580 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1588 96),(R Z5474 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2445 111),Z6739,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3385,Z7580,Z3385,Z3385⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4960 u15 15) u91 91) u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u68 Z1851 68),Z5705,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,Z6927,Z2700,Z2700⟩,⟨Z3683,Z7772,Z3683,Z3683⟩⟩,⟨⟨Z966,(R Z5054 u15 15),Z966,Z966⟩,⟨(R u111 Z2023 111),Z6002,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2846 117),Z7129,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4081 u15 15) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z5232,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2067,Z6126,Z2067,Z2067⟩,⟨(R Z2909 u128 128),Z7197,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4333 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1363,(R (R (R Z5379 u26 26) u90 90) u106 106),Z1363,Z1363⟩,⟨Z2278,(R (R Z6490 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3100 u128 128),Z7444,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4686 u114 114),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5528,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2493,Z6798,Z2493,Z2493⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z670 14),(R Z4999 u15 15),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1935,(R Z5773 u106 106),Z1935,Z1935⟩,⟨(R u117 Z2737 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3761,(R (R Z7822 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4190 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1082 22),Z5311,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6210,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2933 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z304,Z4472,Z304,Z304⟩,⟨Z1475,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1475,Z1475⟩,⟨Z2359,Z6634,Z2359,Z2359⟩,⟨Z3204,(R (R Z7488 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4927 u15 15) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5581,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2634,(R (R Z6847 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3550,Z7699,Z3550,Z3550⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z5017 u15 15) u106 106),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1965,(R Z5806 u114 114),Z1965,Z1965⟩,⟨(R u53 Z2758 53),Z7058,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4270 u26 26) u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R (R Z5331 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R u121 Z2973 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4553 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1530 96),(R (R Z5444 u91 91) u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z6710 u64 64) u128 128),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3331,Z7537,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4946 u15 15) u26 26) u90 90) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1818,Z5677,Z1818,Z1818⟩,⟨Z2672,Z6888,Z2672,Z2672⟩,⟨Z3633,Z7746,Z3633,Z3633⟩⟩,⟨⟨Z859,(R (R Z5042 u15 15) u114 114),Z859,Z859⟩,⟨Z1990,Z5869,Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z7087,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4297 u26 26) u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1216 96),(R (R Z5361 u26 26) u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2239,Z6402,Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,Z4601,Z387,Z387⟩,⟨Z1599,(R (R Z5488 u91 91) u114 114),Z1599,Z1599⟩,⟨Z2454,Z6746,Z2454,Z2454⟩,⟨Z3420,(R (R Z7587 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4965 u15 15) u91 91),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u68 Z1859 68),(R Z5719 u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2713 u114 114),Z6934,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3707,(R (R Z7781 u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨Z970,(R (R Z5194 u26 26) u90 90),Z970,Z970⟩,⟨Z2033,Z6022,Z2033,Z2033⟩,⟨Z2859,(R (R Z7136 u64 64) u128 128),Z2859,Z2859⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z5272 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2072,Z6146,Z2072,Z2072⟩,⟨(R u57 Z2916 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4350 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R Z5384 u26 26) u90 90) u114 114),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2290 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3104 u128 128),Z7457,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4697,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1689 65),(R Z5536 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6817 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R (R Z7651 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u14 Z678 14),(R Z5003 u15 15),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1945,(R Z5779 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2742 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,(R (R Z7836 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4228,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1093 22),(R (R (R (R Z5317 u26 26) u90 90) u91 91) u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2147,Z6234,Z2147,Z2147⟩,⟨(R u121 Z2938 121),Z7295,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z327,(R Z4490 u114 114),Z327,Z327⟩,⟨Z1481,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1481,Z1481⟩,⟨(R u14 Z2363 14),Z6654,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7501,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4932 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1787,(R Z5657 u114 114),Z1787,Z1787⟩,⟨Z2646,Z6854,Z2646,Z2646⟩,⟨Z3583,(R (R Z7729 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5022 u15 15),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1969,(R Z5842 u114 114),Z1969,Z1969⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7066,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4277 u26 26) u90 90),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1176,(R (R Z5336 u26 26) u90 90),Z1176,Z1176⟩,⟨(R Z2212 u47 47),Z6322,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3001 57),Z7357,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4564 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1566,(R Z5455 u91 91),Z1566,Z1566⟩,⟨(R u111 Z2434 111),Z6726,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3341,(R (R Z7560 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z595,(R (R (R Z4950 u15 15) u26 26) u90 90),Z595,Z595⟩,⟨(R u4 Z1828 4),Z5692,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,(R (R Z6900 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3644,Z7755,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5046 u15 15) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2007,Z5962,Z2007,Z2007⟩,⟨(R u53 Z2822 53),Z7098,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4304 u26 26) u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1231 u86 86),(R (R Z5366 u26 26) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2247,Z6430,Z2247,Z2247⟩,⟨Z3072,(R (R Z7410 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z415 65),Z4620,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1635 96),(R Z5493 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2472,Z6768,Z2472,Z2472⟩,⟨Z3428,Z7599,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z658 14),(R Z4972 u15 15),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u68 Z1864 68),(R Z5732 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2717,Z6950,Z2717,Z2717⟩,⟨Z3718,Z7787,Z3718,Z3718⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5201 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨(R Z2881 u64 64),Z7143,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3914 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4060 u15 15) u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),(R (R Z5206 u26 26) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2056,Z6074,Z2056,Z2056⟩,⟨Z2897,Z7159,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4310 u26 26) u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5371 u26 26) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2259,Z6454,Z2259,Z2259⟩,⟨Z3087,(R (R Z7422 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z427 65),Z4672,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1644 96),(R Z5503 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 Z2481 111),(R (R Z6778 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3456,(R (R Z7611 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z663 14),(R Z4978 u15 15),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u117 Z1903 117),Z5744,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,Z7797,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4104 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),Z5297,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2080,Z6170,Z2080,Z2080⟩,⟨(R u57 Z2922 57),Z7253,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4368 u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1450,(R (R Z5389 u26 26) u90 90),Z1450,Z1450⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6566 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R Z3179 u64 64),Z7469,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4708,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1726,(R Z5566 u114 114),Z1726,Z1726⟩,⟨Z2576,Z6829,Z2576,Z2576⟩,⟨Z3534,(R (R Z7672 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u111 Z738 111),(R Z5009 u15 15),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1950,(R Z5786 u106 106),Z1950,Z1950⟩,⟨(R u117 Z2751 117),Z7038,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4257 u26 26) u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R (R Z5323 u26 26) u90 90) u91 91),Z1135,Z1135⟩,⟨Z2154,Z6270,Z2154,Z2154⟩,⟨Z2946,(R (R Z7306 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z333,(R Z4513 u106 106),Z333,Z333⟩,⟨(R Z1498 u125 125),(R (R Z5413 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u14 Z2368 14),Z6674,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7517,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4937 u15 15) u26 26) u90 90) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1805,(R (R Z5666 u106 106) u114 114),Z1805,Z1805⟩,⟨Z2663,(R (R Z6862 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3594,Z7736,Z3594,Z3594⟩⟩,⟨⟨(R u96 Z804 96),(R Z5027 u15 15),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1974,Z5852,Z1974,Z1974⟩,⟨(R (R Z2805 u86 86) u114 114),Z7073,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4288 u26 26) u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1181,(R (R (R Z5353 u26 26) u90 90) u106 106),Z1181,Z1181⟩,⟨(R u111 Z2221 111),(R (R Z6346 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3012 57),Z7366,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4573 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1582 96),(R (R (R Z5467 u91 91) u106 106) u114 114),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z6734,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨Z3357,Z7576,Z3357,Z3357⟩⟩,⟨⟨Z639,(R (R (R Z4956 u15 15) u91 91) u106 106),Z639,Z639⟩,⟨(R u4 Z1837 4),Z5698,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2697,(R (R Z6916 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3675,(R (R Z7768 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z940,(R Z5051 u15 15),Z940,Z940⟩,⟨(R u111 Z2018 111),Z5986,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2843 117),Z7118,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4076 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R (R Z5216 u91 91) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2064,Z6106,Z2064,Z2064⟩,⟨(R Z2906 u128 128),(R (R Z7172 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4326 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1347,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z1347,Z1347⟩,⟨Z2268,Z6470,Z2268,Z2268⟩,⟨Z3094,(R (R Z7433 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z436,(R Z4678 u114 114),Z436,Z436⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5522 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 Z2487 111),Z6787,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3488,(R (R Z7626 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z667 14),(R Z4995 u15 15),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5769 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2732 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3758,(R (R Z7807 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),Z5306,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),Z6186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨Z1472,(R (R Z5400 u26 26) u90 90),Z1472,Z1472⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6602,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3183,(R (R Z7478 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R Z544 u91 91),(R Z4923 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1736,Z5571,Z1736,Z1736⟩,⟨Z2585,Z6843,Z2585,Z2585⟩,⟨Z3545,(R (R Z7687 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z5014 u15 15) u106 106),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1961,Z5800,Z1961,Z1961⟩,⟨(R u53 Z2755 53),Z7053,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4266 u26 26) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R (R Z5328 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2160,(R (R Z6290 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u57 Z2951 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4533,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u22 Z1509 22),(R (R Z5417 u26 26) u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2388,Z6694,Z2388,Z2388⟩,⟨(R u111 Z3257 111),(R (R Z7530 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z4942 u15 15) u26 26) u90 90) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,(R Z5671 u106 106),Z1815,Z1815⟩,⟨Z2668,(R (R Z6877 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3613,Z7742,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R Z5038 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1978,(R Z5861 u114 114),Z1978,Z1978⟩,⟨(R u53 Z2809 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u22 Z1198 22),(R (R Z5358 u26 26) u90 90),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u111 Z2232 111),Z6374,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3026 121),(R (R Z7382 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4586 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1589 96),(R (R Z5475 u91 91) u114 114),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2446 111),Z6740,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4962 u15 15) u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u68 Z1853 68),(R Z5710 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2701,Z6928,Z2701,Z2701⟩,⟨Z3691,(R (R Z7775 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R Z967 u91 91),(R Z5055 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2026,Z6006,Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z7132,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4082 u15 15) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z5252 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2068,Z6130,Z2068,Z2068⟩,⟨(R Z2910 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4334 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1394,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1394,Z1394⟩,⟨Z2285,Z6498,Z2285,Z2285⟩,⟨(R Z3101 u128 128),Z7449,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4688 u114 114),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5531,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2495,(R (R Z6805 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3501,Z7641,Z3501,Z3501⟩⟩,⟨⟨(R u14 Z671 14),(R Z5000 u15 15),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1937,(R (R Z5774 u106 106) u114 114),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z7005,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,Z7823,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4209,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1087 22),(R (R (R Z5313 u26 26) u90 90) u91 91),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6218,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2934 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4473 u106 106),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1476,(R (R (R Z5404 u26 26) u90 90) u114 114),Z1476,Z1476⟩,⟨Z2360,Z6638,Z2360,Z2360⟩,⟨(R (R Z3205 u125 125) u128 128),Z7490,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4928 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5582,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2635,Z6848,Z2635,Z2635⟩,⟨Z3575,(R (R Z7704 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z752,(R (R Z5018 u15 15) u106 106),Z752,Z752⟩,⟨Z1966,Z5811,Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z7059,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4271 u26 26) u90 90),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1162,(R (R Z5333 u26 26) u90 90),Z1162,Z1162⟩,⟨Z2193,Z6306,Z2193,Z2193⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z7343,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4554 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5445 u91 91),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6716,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3333,(R (R Z7538 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4947 u15 15) u26 26) u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1822 4),Z5679,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,Z6892,Z2675,Z2675⟩,⟨Z3637,(R (R Z7747 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5043 u15 15) u114 114),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1998 u47 47),Z5870,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),Z7091,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4298 u26 26) u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1217 96),(R (R Z5362 u26 26) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R (R Z7394 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4604,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1605 u91 91),(R Z5489 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2465,(R (R Z6747 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3422,Z7588,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z655 14),(R Z4967 u15 15),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u68 Z1860 68),Z5720,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2714 u114 114),Z6940,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3710,Z7783,Z3710,Z3710⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5196 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2036,(R (R Z6026 u64 64) u128 128),Z2036,Z2036⟩,⟨Z2865,Z7137,Z2865,Z2865⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5273 u106 106),Z1023,Z1023⟩,⟨Z2073,Z6150,Z2073,Z2073⟩,⟨(R u57 Z2917 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4352 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1438 96),(R (R Z5385 u26 26) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2291 u106 106),Z6534,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7459,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨(R u65 Z1694 65),Z5538,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6821,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,Z7656,Z3528,Z3528⟩⟩,⟨⟨Z732,(R Z5005 u15 15),Z732,Z732⟩,⟨Z1946,(R Z5780 u106 106),Z1946,Z1946⟩,⟨(R u117 Z2744 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3778,(R (R Z7839 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4233,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1100 22),(R (R (R Z5318 u26 26) u90 90) u91 91),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2148,Z6246,Z2148,Z2148⟩,⟨(R u121 Z2942 121),Z7297,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z328,(R Z4492 u114 114),Z328,Z328⟩,⟨Z1487,(R (R Z5408 u26 26) u90 90),Z1487,Z1487⟩,⟨(R u14 Z2364 14),Z6658,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3209 u125 125),Z7503,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4933 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨Z2648,(R (R Z6855 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3586,(R (R Z7732 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z5023 u15 15) u114 114),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1970,Z5845,Z1970,Z1970⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z7067 u64 64) u128 128),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4278 u26 26) u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1177,(R (R Z5337 u26 26) u90 90),Z1177,Z1177⟩,⟨Z2213,Z6326,Z2213,Z2213⟩,⟨(R u57 Z3002 57),Z7358,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4568 u106 106) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1568,(R Z5457 u91 91),Z1568,Z1568⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6727,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3351,(R (R Z7563 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R (R Z4951 u15 15) u26 26) u90 90),Z599,Z599⟩,⟨(R u4 Z1831 4),(R Z5693 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z6902,Z2681,Z2681⟩,⟨Z3647,(R (R Z7758 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z5047 u15 15),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u111 Z2008 111),Z5966,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2833 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4305 u26 26) u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,(R (R (R Z5367 u26 26) u90 90) u114 114),Z1235,Z1235⟩,⟨Z2248,Z6434,Z2248,Z2248⟩,⟨(R Z3073 u64 64),Z7411,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4653,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1637 96),(R (R Z5494 u91 91) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6769,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3430,Z7600,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4973 u15 15) u114 114),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u53 Z1874 53),Z5734,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2718 u114 114),Z6954,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3719,Z7789,Z3719,Z3719⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2047,Z6046,Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R (R Z7144 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z3934 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4062 u15 15) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z990 4),(R (R Z5207 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2059,Z6078,Z2059,Z2059⟩,⟨Z2898,(R (R Z7162 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4311 u26 26) u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1342,(R (R Z5372 u26 26) u90 90),Z1342,Z1342⟩,⟨Z2264,Z6458,Z2264,Z2264⟩,⟨Z3088,Z7428,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z428 65),(R Z4673 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1646 96),(R Z5505 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2482 111),Z6781,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3469,Z7613,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z664 14),(R Z4991 u15 15),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5747,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2726 53),Z6976,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3727,Z7798,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z5301 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2081,Z6174,Z2081,Z2081⟩,⟨(R u57 Z2926 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4378,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1453,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1453,Z1453⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6581,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3180 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z523,Z4726,Z523,Z523⟩,⟨Z1729,Z5567,Z1729,Z1729⟩,⟨Z2581,Z6835,Z2581,Z2581⟩,⟨Z3538,(R (R Z7677 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u111 Z740 111),(R Z5010 u15 15),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1954,(R Z5788 u106 106),Z1954,Z1954⟩,⟨(R (R u117 Z2752 117) u125 125),Z7042,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4258 u26 26) u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,(R (R (R Z5324 u26 26) u90 90) u91 91),Z1137,Z1137⟩,⟨Z2157,Z6274,Z2157,Z2157⟩,⟨(R u57 Z2947 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4514 u106 106),Z334,Z334⟩,⟨(R Z1499 u125 125),(R (R Z5414 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2376 109),Z6682,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7518,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4938 u15 15) u26 26) u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1808,(R Z5667 u106 106),Z1808,Z1808⟩,⟨Z2665,(R (R Z6868 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3596,Z7737,Z3596,Z3596⟩⟩,⟨⟨(R Z806 u78 78),(R Z5028 u15 15),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1975,(R Z5854 u114 114),Z1975,Z1975⟩,⟨Z2806,Z7076,Z2806,Z2806⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4289 u26 26) u90 90) u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R (R Z5354 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u111 Z2222 111),Z6350,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3013 57),(R (R Z7369 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4576 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1583 96),(R (R Z5468 u91 91) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6737,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3359,(R (R Z7577 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4957 u15 15) u91 91),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u4 Z1838 4),Z5699,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,Z6919,Z2698,Z2698⟩,⟨Z3677,Z7770,Z3677,Z3677⟩⟩,⟨⟨Z956,(R Z5052 u15 15),Z956,Z956⟩,⟨(R u111 Z2020 111),Z5990,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2844 117),Z7124,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4077 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z5219 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2065,Z6110,Z2065,Z2065⟩,⟨(R Z2907 u128 128),(R (R Z7187 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4329 u91 91) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1349,Z1349⟩,⟨Z2274,Z6474,Z2274,Z2274⟩,⟨Z3098,Z7439,Z3098,Z3098⟩⟩,⟨⟨Z440,(R Z4679 u114 114),Z440,Z440⟩,⟨(R (R u96 Z1655 96) u128 128),Z5525,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 Z2489 111),Z6789,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3489,(R (R Z7629 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4996 u15 15) u114 114),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5770 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2735 53),Z6992,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,(R (R Z7814 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z5307,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6190,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2930 121),Z7273,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4410,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1473,(R (R Z5401 u26 26) u90 90),Z1473,Z1473⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6626 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3184 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4925 u15 15),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1760 u106 106),(R Z5573 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6844,Z2613,Z2613⟩,⟨Z3547,Z7688,Z3547,Z3547⟩⟩,⟨⟨(R u111 Z747 111),(R (R (R Z5015 u15 15) u106 106) u114 114),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1963,Z5801,Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z7056,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4268 u26 26) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1156,(R (R Z5329 u26 26) u90 90),Z1156,Z1156⟩,⟨Z2161,Z6294,Z2161,Z2161⟩,⟨(R u57 Z2952 57),Z7338,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4542,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u14 Z1510 14),(R Z5424 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6697 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7531,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4943 u15 15) u26 26) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1816,Z5673,Z1816,Z1816⟩,⟨Z2670,(R (R Z6880 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3620,Z7743,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),(R Z5040 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1983,Z5865,Z1983,Z1983⟩,⟨(R u53 Z2810 53),Z7085,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4294 u26 26) u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),(R (R Z5359 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2233 111),Z6394,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3027 121),Z7384,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4596,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1593,(R Z5476 u91 91),Z1593,Z1593⟩,⟨(R u111 Z2447 111),Z6742,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3388,Z7583,Z3388,Z3388⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4963 u15 15) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u68 Z1854 68),(R Z5713 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2709,(R (R Z6931 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3692,Z7777,Z3692,Z3692⟩⟩,⟨⟨(R Z968 u91 91),(R Z5056 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R u117 Z2848 117),Z7133,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4084 u15 15) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z5261,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2070,Z6133,Z2070,Z2070⟩,⟨(R Z2911 u128 128),Z7221,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4344 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5381 u26 26) u90 90) u106 106),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2287,Z6514,Z2287,Z2287⟩,⟨Z3102,(R (R Z7452 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4693,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1659,Z5533,Z1659,Z1659⟩,⟨Z2498,Z6809,Z2498,Z2498⟩,⟨Z3503,(R (R Z7642 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u14 Z672 14),(R Z5001 u15 15),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1939,(R (R Z5775 u106 106) u114 114),Z1939,Z1939⟩,⟨(R u117 Z2740 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,(R (R Z7826 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4213 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1088 22),(R (R (R Z5315 u26 26) u90 90) u91 91),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2138,Z6226,Z2138,Z2138⟩,⟨(R u121 Z2936 121),(R (R Z7289 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z315,Z4477,Z315,Z315⟩,⟨Z1478,(R (R (R Z5405 u26 26) u90 90) u114 114),Z1478,Z1478⟩,⟨(R u14 Z2361 14),Z6646,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7492,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4930 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2639,Z6851,Z2639,Z2639⟩,⟨Z3577,(R (R Z7722 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z758,(R (R Z5019 u15 15) u106 106),Z758,Z758⟩,⟨Z1967,(R Z5838 u114 114),Z1967,Z1967⟩,⟨(R u53 (R u22 Z2760 22) 53),Z7062,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4273 u26 26) u90 90) u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1165,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1165,Z1165⟩,⟨Z2198,Z6310,Z2198,Z2198⟩,⟨Z2999,Z7349,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),(R Z4556 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1553,(R Z5447 u91 91),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2431 109) 111),Z6719,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨Z3335,(R (R Z7551 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4948 u15 15) u26 26) u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1825 4),(R Z5687 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6896,Z2677,Z2677⟩,⟨Z3641,Z7750,Z3641,Z3641⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z5044 u15 15) u114 114),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R Z2001 u47 47),Z5954,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4301 u26 26) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2243,Z6418,Z2243,Z2243⟩,⟨(R u121 Z3039 121),(R (R Z7397 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4608,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1633 96),(R Z5490 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2467,(R (R Z6763 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3425,(R (R Z7596 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z656 14),(R Z4968 u15 15),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u68 Z1862 68),Z5723,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2715 u114 114),Z6941,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3712,Z7785,Z3712,Z3712⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5197 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2038,Z6030,Z2038,Z2038⟩,⟨Z2878,Z7140,Z2878,Z2878⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4097 u15 15) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5276 u106 106),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2076,Z6154,Z2076,Z2076⟩,⟨(R u57 Z2918 57),Z7242,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z225,(R Z4353 u91 91),Z225,Z225⟩,⟨(R u96 Z1439 96),(R (R Z5386 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2292 u106 106),Z6553,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7460 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4700,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1698 65),(R Z5544 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6824,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,(R (R Z7659 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z733,(R (R Z5006 u15 15) u114 114),Z733,Z733⟩,⟨Z1947,(R Z5783 u106 106),Z1947,Z1947⟩,⟨(R u117 Z2745 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3780,(R (R Z7842 u64 64) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4237,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1101 22),(R (R (R Z5320 u26 26) u90 90) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2149,Z6250,Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z7298,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z329,Z4493,Z329,Z329⟩,⟨(R Z1495 u125 125),(R (R Z5409 u26 26) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2365,Z6666,Z2365,Z2365⟩,⟨Z3211,Z7508,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),(R Z4934 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1789,Z5662,Z1789,Z1789⟩,⟨Z2649,Z6857,Z2649,Z2649⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩,⟨⟨(R u96 Z792 96),(R Z5024 u15 15),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1971,Z5846,Z1971,Z1971⟩,⟨(R u117 Z2781 117),Z7070,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4279 u26 26) u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R (R Z5338 u26 26) u90 90),Z1178,Z1178⟩,⟨(R Z2215 u47 47),Z6330,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3003 57),Z7360,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4569 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1571,(R (R Z5458 u91 91) u114 114),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z6730 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3352,(R (R Z7566 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z4952 u15 15) u91 91),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u4 Z1833 4),(R Z5694 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z6904,Z2683,Z2683⟩,⟨Z3651,Z7759,Z3651,Z3651⟩⟩,⟨⟨Z917,(R Z5048 u15 15),Z917,Z917⟩,⟨Z2010,Z5970,Z2010,Z2010⟩,⟨(R u117 Z2834 117),Z7113,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4306 u26 26) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R (R Z5368 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z6442,Z2253,Z2253⟩,⟨(R Z3074 u64 64),Z7412,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4656,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1638 96),(R (R Z5496 u91 91) u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6774,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3441,Z7601,Z3441,Z3441⟩⟩,⟨⟨(R u14 Z660 14),(R Z4975 u15 15),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u53 Z1877 53),Z5736,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2721 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3721,(R (R Z7790 u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5203 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨Z2891,Z7148,Z2891,Z2891⟩,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4064 u15 15) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R (R Z5212 u91 91) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2061,Z6094,Z2061,Z2061⟩,⟨Z2901,(R (R Z7166 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4312 u26 26) u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1344,(R (R (R Z5373 u26 26) u90 90) u106 106),Z1344,Z1344⟩,⟨Z2266,Z6462,Z2266,Z2266⟩,⟨Z3092,Z7429,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z430 65),(R Z4674 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1649 96),(R Z5507 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2484 111),Z6783,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3471,(R (R Z7617 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4992 u15 15) u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u117 Z1907 117),(R Z5757 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z6977,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3729,(R (R Z7802 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4110 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R Z5302 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2082,Z6178,Z2082,Z2082⟩,⟨(R u57 Z2927 57),Z7259,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4386,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1469,(R (R Z5398 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z6597 u64 64) u128 128),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R Z3181 u64 64),Z7474,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4921 u15 15) u26 26) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1734,Z5568,Z1734,Z1734⟩,⟨Z2582,(R (R Z6838 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3539,(R (R Z7681 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u111 Z741 111),(R Z5011 u15 15),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨Z2753,Z7048,Z2753,Z2753⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4260 u26 26) u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R (R (R Z5325 u26 26) u90 90) u91 91),Z1146,Z1146⟩,⟨Z2158,Z6278,Z2158,Z2158⟩,⟨(R u57 Z2948 57),Z7323,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4528,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1500,(R (R Z5415 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u109 Z2377 109),(R (R Z6685 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3237 u47 47),Z7520,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4940 u15 15) u26 26) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1813,(R Z5668 u106 106),Z1813,Z1813⟩,⟨Z2666,Z6870,Z2666,Z2666⟩,⟨Z3610,Z7739,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5036 u15 15) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1976,(R Z5856 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2807 53),Z7077,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4290 u26 26) u90 90) u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u22 Z1186 22),(R (R Z5356 u26 26) u90 90),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u111 Z2226 111),Z6358,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3014 57),Z7373,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4578 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1587 96),(R (R Z5469 u91 91) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u111 Z2444 111),Z6738,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3382,Z7579,Z3382,Z3382⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4959 u15 15) u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u68 Z1848 68),Z5702,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,Z6923,Z2699,Z2699⟩,⟨Z3682,Z7771,Z3682,Z3682⟩⟩,⟨⟨(R Z964 u91 91),(R Z5053 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u111 Z2021 111),Z5994,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2845 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4080 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z5228,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2066,Z6122,Z2066,Z2066⟩,⟨Z2908,Z7191,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4332 u91 91) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1358,(R (R (R Z5378 u26 26) u90 90) u106 106),Z1358,Z1358⟩,⟨Z2276,Z6486,Z2276,Z2276⟩,⟨(R Z3099 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4680 u114 114),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5526 u114 114),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2491,(R (R Z6792 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3495,(R (R Z7632 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z669 14),(R Z4998 u15 15),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1924,(R Z5772 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6997,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3760,(R (R Z7817 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4120 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1077 22),Z5309,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4418,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1474,(R (R Z5402 u26 26) u90 90),Z1474,Z1474⟩,⟨Z2348,Z6630,Z2348,Z2348⟩,⟨Z3203,(R (R Z7485 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z546,(R Z4926 u15 15),Z546,Z546⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5576 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2623,Z6846,Z2623,Z2623⟩,⟨Z3548,(R (R Z7696 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z5016 u15 15) u106 106),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1964,(R Z5802 u114 114),Z1964,Z1964⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7057,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4269 u26 26) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,(R (R (R Z5330 u26 26) u90 90) u106 106),Z1158,Z1158⟩,⟨Z2162,Z6298,Z2162,Z2162⟩,⟨(R u57 Z2954 57),Z7339,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4552,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u22 (R u14 Z1520 14) 22),(R Z5428 u91 91),(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z6698 u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3325,Z7533,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4945 u15 15) u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1817,Z5675,Z1817,Z1817⟩,⟨Z2671,(R (R Z6883 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3632,Z7744,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),(R Z5041 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1984,Z5867,Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z7086,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4296 u26 26) u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1213 96),(R (R Z5360 u26 26) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u111 Z2234 111),(R (R Z6398 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3028 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z384,(R Z4600 u114 114),Z384,Z384⟩,⟨Z1594,(R Z5478 u91 91),Z1594,Z1594⟩,⟨(R u111 Z2452 111),Z6744,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3417,Z7586,Z3417,Z3417⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4964 u15 15) u91 91),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u68 Z1857 68),Z5718,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2710,Z6933,Z2710,Z2710⟩,⟨Z3696,Z7778,Z3696,Z3696⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5193 u26 26) u90 90) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2032,Z6014,Z2032,Z2032⟩,⟨Z2857,Z7135,Z2857,Z2857⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4085 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z5271 u106 106) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2071,Z6142,Z2071,Z2071⟩,⟨(R u57 Z2914 57),Z7225,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4348 u91 91) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1419 u32 32),(R (R Z5383 u26 26) u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2289 u106 106),Z6526,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3103 u128 128),Z7453,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4696,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u1 Z1663 1),Z5535,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z6813,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3505,Z7643,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z5002 u15 15) u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1942,(R (R Z5776 u106 106) u114 114),Z1942,Z1942⟩,⟨(R u117 Z2741 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R (R Z7829 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4217,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1090 22),(R (R (R Z5316 u26 26) u90 90) u91 91),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2140,(R (R Z6230 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u121 Z2937 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z317,Z4480,Z317,Z317⟩,⟨Z1479,(R (R (R Z5406 u26 26) u90 90) u114 114),Z1479,Z1479⟩,⟨Z2362,(R (R Z6650 u64 64) u128 128),Z2362,Z2362⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7500 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4931 u15 15) u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1782,Z5585,Z1782,Z1782⟩,⟨Z2645,Z6852,Z2645,Z2645⟩,⟨Z3582,(R (R Z7726 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5020 u15 15) u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1968,(R Z5841 u114 114),Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z7064,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1166,(R (R Z5335 u26 26) u90 90),Z1166,Z1166⟩,⟨(R Z2210 u47 47),Z6318,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4562 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1564,(R (R Z5448 u91 91) u114 114),Z1564,Z1564⟩,⟨(R u111 Z2432 111),Z6725,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3337,(R (R Z7556 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4949 u15 15) u26 26) u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1827 4),Z5691,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z6897,Z2678,Z2678⟩,⟨Z3642,(R (R Z7753 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5045 u15 15) u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u111 Z2005 111),Z5958,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2821 53),Z7095,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4302 u26 26) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),(R (R Z5364 u26 26) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2245,Z6422,Z2245,Z2245⟩,⟨Z3052,Z7402,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z398 1),Z4610,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1634 96),(R Z5492 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2469,Z6764,Z2469,Z2469⟩,⟨Z3427,Z7597,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4969 u15 15) u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u68 Z1863 68),Z5724,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u114 114),(R (R Z6945 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3713,(R (R Z7786 u64 64) u128 128),Z3713,Z3713⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5198 u26 26) u90 90) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2039,Z6034,Z2039,Z2039⟩,⟨(R Z2880 u64 64),Z7141,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4100 u15 15) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5294,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2077,Z6162,Z2077,Z2077⟩,⟨(R u57 Z2920 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4358 u91 91),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5387 u26 26) u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2293,Z6554,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7467 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4701,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1706,(R Z5547 u106 106),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6825,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7661,Z3531,Z3531⟩⟩,⟨⟨(R u111 Z735 111),(R Z5007 u15 15),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1948,(R Z5784 u106 106),Z1948,Z1948⟩,⟨(R u117 Z2747 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3782,(R (R Z7845 u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4252,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),Z1129,Z1129⟩,⟨Z2150,Z6254,Z2150,Z2150⟩,⟨(R u121 Z2944 121),Z7301,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z330,Z4496,Z330,Z330⟩,⟨(R Z1496 u125 125),(R (R Z5411 u26 26) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u14 Z2366 14),(R (R Z6669 u64 64) u128 128),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7510,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4935 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1799,(R Z5663 u106 106),Z1799,Z1799⟩,⟨Z2660,Z6859,Z2660,Z2660⟩,⟨Z3591,Z7734,Z3591,Z3591⟩⟩,⟨⟨(R u96 Z794 96),(R Z5025 u15 15),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1972,Z5848,Z1972,Z1972⟩,⟨(R u117 Z2782 117),Z7071,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4285 u26 26) u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,(R (R Z5339 u26 26) u90 90),Z1179,Z1179⟩,⟨(R u111 Z2216 111),Z6334,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3010 57),(R (R Z7361 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4570 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5460 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6732,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩,⟨⟨Z637,(R (R Z4954 u15 15) u91 91),Z637,Z637⟩,⟨(R u4 Z1834 4),(R Z5695 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2689,Z6907,Z2689,Z2689⟩,⟨Z3671,(R (R Z7762 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨Z935,(R Z5049 u15 15),Z935,Z935⟩,⟨(R u111 Z2011 111),Z5974,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2835 117),Z7114,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4308 u26 26) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),(R (R Z5369 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R (R Z6446 u64 64) u128 128),Z2254,Z2254⟩,⟨(R Z3075 u64 64),Z7414,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4666,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1640 96),(R Z5500 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6775,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3443,Z7603,Z3443,Z3443⟩⟩,⟨⟨(R u14 Z661 14),(R Z4976 u15 15),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u53 Z1881 53),Z5737,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2722 53),Z6962,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3722,(R (R Z7793 u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5204 u26 26) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2053,Z6054,Z2053,Z2053⟩,⟨Z2892,(R (R Z7151 u64 64) u128 128),Z2892,Z2892⟩,(R Z4056 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26761 ok26761)
