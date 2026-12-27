import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s39178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359011) (lf 1153012774004375572) (lf 90117)) (node (lf 87650737709102135901454371) (lf 1026933973798649934) (lf 1044953873423073368) (lf 87650737709102135901454371)) (node (lf 5436416071) (lf 9298140900131284402234) (lf 5436416071) (lf 5436416071)) (node (lf 16175145189) (lf 140754333990944) (lf 16175145189) (lf 16175145189))) (node (node (lf 1253521) (lf 3342673) (lf 846764701210902554) (lf 1253521)) (node (lf 12684976293) (lf 1080987064797626464) (lf 12684976293) (lf 12684976293)) (node (lf 53331750412365) (lf 8043744299713359953998) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 107764756996164) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422773267) (lf 3416479) (lf 6789149506826970382372) (lf 3422773267)) (node (lf 65424767508503) (lf 1135020364117164084) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 9372026971011221946454) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800679) (lf 1153002877862707212) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 1135007170716205110) (lf 8560118009296671146032) (lf 12550627467)) (node (lf 140200551866551) (lf 1135007169977679926) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345474265) (lf 140754333843470) (lf 141302345474265) (lf 141302345474265)) (node (lf 1720444884832141374) (lf 846761401870663694) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1597573) (lf 3506485) (lf 1044938477575929876) (lf 1597573)) (node (lf 1026913085091496068) (lf 123151745449991) (lf 1153049060707205182) (lf 1026913085091496068)) (node (lf 1663051) (lf 927853679062138956) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 140752723410980) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3440987) (lf 120958896783386) (lf 9597722763)) (node (lf 1062952877562298508) (lf 1144039658134208519) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 101553901283135817486237712) (lf 9371954909019137376334) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347177) (lf 1022424880303865918) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 139647037456389) (lf 140750106165284) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 1035947767908483124) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853195) (lf 9372081016405773746266) (lf 14832853195) (lf 14832853195)) (node (lf 17249001705) (lf 6493992581253686394892) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684894357) (lf 1026922978548154426) (lf 7969876242132420296752) (lf 12684894357)) (node (lf 97322144410151951708749891) (lf 8855446061760190873654) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930162274341) (lf 1022435872601735188) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224686305) (lf 846773496498749454) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 565253) (lf 3506491) (lf 1153006177068728342) (lf 565253)) (node (lf 3288670247) (lf 139646903238740) (lf 127558113624144) (lf 3288670247)) (node (lf 44535388921925) (lf 8043744298613848326220) (lf 44535388921925) (lf 44535388921925)) (node (lf 1663147) (lf 1022418282294476848) (lf 1663147) (lf 1663147))) (node (node (lf 13758505101) (lf 3457383) (lf 1153012774809681952) (lf 13758505101)) (node (lf 11142328850567661928462) (lf 1144052852743716988) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 48933972369429) (lf 1135026961187029076) (lf 48933972369429) (lf 48933972369429)) (node (lf 974899) (lf 1022435875957178438) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 119855827861556) (lf 7305703377987562766374) (lf 3825410071)) (node (lf 12416639129) (lf 1144052852273938484) (lf 12416639129) (lf 12416639129)) (node (lf 15101288663) (lf 9372026979807314968678) (lf 15101288663) (lf 15101288663)) (node (lf 1153056760913526968) (lf 7010591487311040937996) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805797007) (lf 112159112200268) (lf 972880885953790008) (lf 10805797007)) (node (lf 97926681115941660810297348) (lf 8412634134196832010298) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65428391796839) (lf 140754333909014) (lf 65428391796839) (lf 65428391796839)) (node (lf 3293449) (lf 8560172033800502018062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335877) (lf 3162439) (lf 855787293360242710) (lf 335877)) (node (lf 12416589993) (lf 1026940570734198874) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097464460) (lf 8486529206778466173004) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484301) (lf 103366441852984) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 3457393) (lf 855771895499833376) (lf 5435957261)) (node (lf 12282388643) (lf 927853678659469364) (lf 12282388643) (lf 12282388643)) (node (lf 14564384979) (lf 8265123247394833252438) (lf 14564384979) (lf 14564384979)) (node (lf 2056371) (lf 17181728988) (lf 2056371) (lf 2056371))) (node (node (lf 14564139161) (lf 139646432870407) (lf 855775194034716710) (lf 14564139161)) (node (lf 1548475) (lf 8855355989767643299894) (lf 1548475) (lf 1548475)) (node (lf 1761487) (lf 882782501033508876) (lf 1761487) (lf 1761487)) (node (lf 1711436586065756268) (lf 1153030365653811212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237135) (lf 1080976069815566412) (lf 882809993186279486) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 1008908577555513402) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1022407286104293408) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 1153006176934510612) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 7231916391796985692180) (lf 155655)) (node (lf 11476983971) (lf 1135020364721520718) (lf 140753059151976) (lf 11476983971)) (node (lf 5973286981) (lf 9298167921729048674362) (lf 5973286981) (lf 5973286981)) (node (lf 15638241449) (lf 103365099675684) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646745) (lf 3490133) (lf 846767999745835034) (lf 1646745)) (node (lf 11879620749) (lf 1135030259721961479) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434569) (lf 9298122896727891165262) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788341966) (lf 15235252304) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14161191059) (lf 3539325) (lf 747687703466000420) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 123151745450036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 8855446081551400173658) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 7231799293808627335180) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 918836587491065914) (lf 891816092124102704) (lf 14698373275)) (node (lf 4228325425) (lf 8412679167994082541622) (lf 4228325425) (lf 4228325425)) (node (lf 827491) (lf 1022408384810631188) (lf 827491) (lf 827491)) (node (lf 17249067247) (lf 846764700405596174) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1597575) (lf 3473719) (lf 8560145015501272629268) (lf 1597575)) (node (lf 3691307043) (lf 125353386082388) (lf 1044942872669454404) (lf 3691307043)) (node (lf 6107521091) (lf 8412643151291691417676) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 124807187578918) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3318163) (lf 7969876230037792391194) (lf 13624270987)) (node (lf 3288686607) (lf 1080990363466727526) (lf 3288686607) (lf 3288686607)) (node (lf 5839167571) (lf 9298194954321929224270) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 1022435875420307518) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10256632912558071889926) (lf 102263507337268) (lf 990896382632509476) (lf 10256632912558071889926)) (node (lf 9076626847213796245654) (lf 1026943867054456884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569883) (lf 8855473106447699329120) (lf 14698569883) (lf 14698569883)) (node (lf 16577667257) (lf 738667310071709708) (lf 16577667257) (lf 16577667257))) (node (node (lf 14832607393) (lf 1080966174210916410) (lf 1153030368069730352) (lf 14832607393)) (node (lf 13624729795) (lf 8855464076158700388406) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 140752723279892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3187075) (lf 828740402130911246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1613957) (lf 3408193) (lf 1153009475603660822) (lf 1613957)) (node (lf 3825541157) (lf 981902375571374166) (lf 140753059414120) (lf 3825541157)) (node (lf 44535388872717) (lf 8855401037858544992332) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 138001327194160) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301723147) (lf 3211625) (lf 990888685782564896) (lf 5301723147)) (node (lf 7583703057) (lf 100061195714612) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 1080987063388209236) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395718072385586) (lf 140754334302278) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 125351036878855) (lf 1153018272770555942) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 8412553067204515938358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101255887) (lf 124807724097604) (lf 15101255887) (lf 15101255887)) (node (lf 1153055660596461752) (lf 855787292689154060) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12819112087) (lf 963882476215304199) (lf 855785089639366712) (lf 12819112087)) (node (lf 125907840344261) (lf 9371864826031473524794) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 103364428587034) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 140747018469390) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3375437) (lf 855766397941694486) (lf 598041)) (node (lf 352291) (lf 1035947770123173978) (lf 352291) (lf 352291)) (node (lf 44535523139599) (lf 8855473095452583051340) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211047) (lf 1022424879901212728) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 3391859) (lf 1153029267484344352) (lf 9731956877)) (node (lf 837769598262853778) (lf 1008918473160097844) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415303) (lf 9371927891819419615318) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056518695862450) (lf 6051171644292049518604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707979) (lf 918834388602028086) (lf 1153029267886997542) (lf 50031738707979)) (node (lf 1564735) (lf 7896134305132256542774) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 124809334849548) (lf 1843297) (lf 1843297)) (node (lf 208915598835820) (lf 8560262104693537964044) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1318945) (lf 1144026463994478597) (lf 120959031279678) (lf 1318945)) (node (lf 127008023060679) (lf 1144016568389894202) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 103364831240224) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227927) (lf 720657309608706068) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 7010591491709087449108) (lf 548875)) (node (lf 55528894275619) (lf 1144027564110495822) (lf 8560172060188781084734) (lf 55528894275619)) (node (lf 7047159881) (lf 9298185936127558189114) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1022424878559035428) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3490135) (lf 846773497304055834) (lf 1006739467)) (node (lf 15906250893) (lf 1144037459110920199) (lf 15906250893) (lf 15906250893)) (node (lf 53331750395977) (lf 8486484171881704013902) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 14765490275) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 3441023) (lf 990888686051000356) (lf 12013756563)) (node (lf 105015777091751) (lf 139646433132596) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 8855464095949909688410) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 6493974566855176880140) (lf 2023655) (lf 2023655))) (node (node (lf 14832378011) (lf 927843786880041018) (lf 1044938479454978096) (lf 14832378011)) (node (lf 1441185969377509408) (lf 8265123229802647207990) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1876195) (lf 124807187431444) (lf 1876195) (lf 1876195)) (node (lf 9445881521099734106302) (lf 7231862345302922264590) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3227961) (lf 8560172037099036901396) (lf 1335443)) (node (lf 127005875298467) (lf 131948912214021) (lf 1044943972181082182) (lf 127005875298467)) (node (lf 14698520779) (lf 963882476215369804) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 1022425978204897318) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3490145) (lf 990910675612794906) (lf 1155085)) (node (lf 4228259855) (lf 1144040758115811430) (lf 4228259855) (lf 4228259855)) (node (lf 6107586627) (lf 1008923970718318676) (lf 6107586627) (lf 6107586627)) (node (lf 1153054011731804336) (lf 1022425980218163268) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12282175639) (lf 112159246352436) (lf 1153029267752779812) (lf 12282175639)) (node (lf 3825655861) (lf 1144037459110920244) (lf 3825655861) (lf 3825655861)) (node (lf 139103053766861) (lf 9372026976508780085344) (lf 139103053766861) (lf 139103053766861)) (node (lf 16443580633) (lf 1153012773467504652) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832607373) (lf 1135009369739460666) (lf 140749300170800) (lf 14832607373)) (node (lf 1613893) (lf 9298239977124063477814) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022408384944848918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3416479) (lf 972880883135217678) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3547567) (lf 7305658333195195957270) (lf 319495)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 8486484170782192386124) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 124806381568048) (lf 8389501005) (lf 8389501005))) (node (node (lf 927820697673220230) (lf 3359083) (lf 990893083829141536) (lf 927820697673220230)) (node (lf 1466419) (lf 1135007169977434164) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1135032458745249876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 17180680272) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 131950321729588) (lf 828753596270444582) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 9371783759039157452854) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2089185) (lf 1022407284762116108) (lf 2089185) (lf 2089185)) (node (lf 1007707) (lf 140750105968652) (lf 1007707) (lf 1007707))) (node (node (lf 1564833) (lf 1008918475643289676) (lf 990899682509619256) (lf 1564833)) (node (lf 1026932878448541828) (lf 8265069188806141919290) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 1022424877887946778) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211535) (lf 1153049057485979662) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187975) (lf 3408207) (lf 1153030366324899862) (lf 1187975)) (node (lf 1400995) (lf 1135026961925505114) (lf 1400995) (lf 1400995)) (node (lf 100949364581849158054887438) (lf 9372026965513663807564) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 124809335210040) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 3539315) (lf 972865486348484640) (lf 11879456909)) (node (lf 11363716797751741530148) (lf 1144026463994478644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430036119) (lf 9371954913417183887446) (lf 14430036119) (lf 14430036119)) (node (lf 8389566517) (lf 1152999579327774732) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270064576834265098) (lf 981884783251111990) (lf 1153040263003439142) (lf 1270064576834265098)) (node (lf 516151) (lf 8855364996966898057270) (lf 516151) (lf 516151)) (node (lf 193520556703776) (lf 1022398488803180558) (lf 193520556703776) (lf 193520556703776)) (node (lf 9445872513900345131228) (lf 6051198666989325418510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319065) (lf 113258623828046) (lf 140750643232836) (lf 1319065)) (node (lf 127008023109831) (lf 8486466146488078221370) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960348811304) (lf 1022424878290599968) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195163) (lf 1153009475469443092) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 882808890990297108) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 119852807913479) (lf 140750239694910) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 9371981919621785370682) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 90168208523300) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3277145) (lf 1153022670011826202) (lf 1812062219)) (node (lf 846773498378748044) (lf 1080989263955099748) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62127843418129) (lf 8412724217184495861838) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 17181409379) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801122323) (lf 9060122629) (lf 1153022670682914852) (lf 46732801122323)) (node (lf 135802102669479) (lf 1135024762163740724) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558312547387064346) (lf 9298194960918998990938) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17114783927) (lf 720652911562194956) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845197) (lf 963872583899070522) (lf 990896383437815856) (lf 12684845197)) (node (lf 1441185969377509408) (lf 9298140897932261146678) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1876069) (lf 882786899080019988) (lf 1876069) (lf 1876069)) (node (lf 17249067249) (lf 747675608838094862) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1089541) (lf 3359035) (lf 140747421122580) (lf 1089541)) (node (lf 1035927981128999046) (lf 138546787287045) (lf 140752253927494) (lf 1035927981128999046)) (node (lf 13893197963) (lf 1035940071327039564) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 124809335062566) (lf 1958059) (lf 1958059))) (node (node (lf 1207006482650996740) (lf 3457381) (lf 6493992592248802672672) (lf 1207006482650996740)) (node (lf 7449600039) (lf 1135039056553410672) (lf 7449600039) (lf 7449600039)) (node (lf 14430134419) (lf 1008926169741606996) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1044959921273897028) (lf 958547) (lf 958547))) (node (node (lf 7896026202252887867526) (lf 5637570567) (lf 1044956070835716132) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 1135033558256894004) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 9298240002412830916708) (lf 15101305037) (lf 15101305037)) (node (lf 17248886969) (lf 792710505600253964) (lf 17248886969) (lf 17248886969))) (node (node (lf 990895282853200012) (lf 1144016568994218042) (lf 140752253747248) (lf 990895282853200012)) (node (lf 55531042054213) (lf 918836584202731578) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 124804636737558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178761) (lf 990896381156114446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3227973) (lf 1153018271696814102) (lf 1368199)) (node (lf 15637749927) (lf 1135024762768031830) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 8412724216084984234060) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974509) (lf 140749300326448) (lf 1974509) (lf 1974509))) (node (node (lf 3288473615) (lf 3285391) (lf 972880884343177248) (lf 3288473615)) (node (lf 3959873587) (lf 1008908577555300404) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 1144040757645852756) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023635) (lf 1044959922616074328) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 138546787024903) (lf 1044938478783889446) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 8043699250522946633782) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554575) (lf 1022418279878557708) (lf 17114554575) (lf 17114554575)) (node (lf 2056411) (lf 1153025967607234572) (lf 2056411) (lf 2056411))) (node (node (lf 12819062927) (lf 1035940071326973957) (lf 140749837041720) (lf 12819062927)) (node (lf 56630151028807) (lf 9298086856935755857978) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 124809334964250) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178773) (lf 7010438369321756573716) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187973) (lf 3178833) (lf 990910675344359446) (lf 1187973)) (node (lf 12550758539) (lf 1144034161180262490) (lf 12550758539) (lf 12550758539)) (node (lf 16040714439) (lf 1008919572671791182) (lf 16040714439) (lf 16040714439)) (node (lf 1040495) (lf 104466221916222) (lf 1040495) (lf 1040495))) (node (node (lf 1543675923) (lf 3187075) (lf 1044956070567280672) (lf 1543675923)) (node (lf 31339772796951) (lf 1008919572671742004) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 8855473100950141190230) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072821) (lf 7231790286609372577804) (lf 2072821) (lf 2072821))) (node (node (lf 1532059) (lf 1035927978779656246) (lf 7231952435987167510576) (lf 1532059)) (node (lf 69823216705591) (lf 981884780365381686) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304993) (lf 78071970005006) (lf 15101304993) (lf 15101304993)) (node (lf 9335178535360133824700) (lf 8559955861018387841038) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100813457) (lf 981897974504865799) (lf 118759872987216) (lf 15100813457)) (node (lf 8486466157489772093574) (lf 8265123232001670463546) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608659625) (lf 1022435873407041568) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211553) (lf 7231862348601457147924) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3457315) (lf 6789194534027151147028) (lf 155653)) (node (lf 11208532131) (lf 1035941173053407310) (lf 140751985410136) (lf 11208532131)) (node (lf 5973286983) (lf 9371927876426256826426) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 1022408385884373028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1384593) (lf 3375445) (lf 1153009475872096282) (lf 1384593)) (node (lf 11476967565) (lf 1080987064931844192) (lf 11476967565) (lf 11476967565)) (node (lf 62127843434573) (lf 8265105228598277226574) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 108864268427334) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 3441021) (lf 7010510435711887654948) (lf 10134659219)) (node (lf 34638307581975) (lf 1144027563506122804) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 9372081014206750490710) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800663) (lf 6051207673089068548108) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 1144014369836744758) (lf 1153022671488221232) (lf 14698111115)) (node (lf 17114325179) (lf 1144014369366638646) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 1022401787740766228) (lf 123709890961569) (lf 123709890961569)) (node (lf 1720444884832075838) (lf 1153006176531857422) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1138823) (lf 3522869) (lf 140750106034196) (lf 1138823)) (node (lf 1368103) (lf 123154362794068) (lf 891820483728162884) (lf 1368103)) (node (lf 5302231115) (lf 7896134317226884448332) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 140754334023716) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3473755) (lf 1044938477978583066) (lf 10403029131)) (node (lf 1062952877964951692) (lf 1144039658738401380) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 101553901350691461298454544) (lf 9298185947122674466894) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057856689) (lf 104460249071678) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876947) (lf 139646903238663) (lf 7231979450987862016036) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 1080983764853276724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853147) (lf 8855464099248444571744) (lf 14832853147) (lf 14832853147)) (node (lf 17249001689) (lf 7010501415318493364236) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832378005) (lf 1026922978682372154) (lf 990899681972748336) (lf 14832378005)) (node (lf 13356277955) (lf 9298167919530025418806) (lf 13356277955) (lf 13356277955)) (node (lf 64328208785445) (lf 124809334915092) (lf 64328208785445) (lf 64328208785445)) (node (lf 17248952545) (lf 792711605111881742) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1155205) (lf 3522875) (lf 6789122477532624715798) (lf 1155205)) (node (lf 3825541159) (lf 139646433132551) (lf 17181671504) (lf 3825541159)) (node (lf 44535388921869) (lf 8265105227498765598796) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023323630321834) (lf 103365904982064) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1679501) (lf 3506535) (lf 846773497706709024) (lf 1679501)) (node (lf 1450033) (lf 1144052852273938439) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1144034160575987796) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 124809335324742) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 123154228576308) (lf 7969786164642314584102) (lf 5972893719)) (node (lf 101717040758936) (lf 7600896327959819272246) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101288655) (lf 9372081023002843512934) (lf 15101288655) (lf 15101288655)) (node (lf 1153056760913395896) (lf 7231952416195958210572) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12819112091) (lf 112155823800327) (lf 120958897029176) (lf 12819112091)) (node (lf 112713432342723) (lf 8486421110491804434490) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427989127207) (lf 1022405086678351898) (lf 65427989127207) (lf 65427989127207)) (node (lf 3326217) (lf 1153029266276384782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3227975) (lf 972880883672088598) (lf 335889)) (node (lf 15637815465) (lf 1026940570868416602) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 8855464088253328293964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2072813) (lf 124807187726392) (lf 2072813) (lf 2072813))) (node (node (lf 3288604689) (lf 3482023) (lf 990896382364074016) (lf 3288604689)) (node (lf 12282388627) (lf 112155823800372) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 8412697199984778100822) (lf 14564384967) (lf 14564384967)) (node (lf 1859795) (lf 17181925596) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576596) (lf 139647037456436) (lf 990896382766727206) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 9298077847537477845046) (lf 16980091067) (lf 16980091067)) (node (lf 2089175) (lf 1022425976460066828) (lf 2089175) (lf 2089175)) (node (lf 208915598884980) (lf 120955674951692) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1564823) (lf 1135019264605519877) (lf 891817192441036862) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 1035930175722389562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 1022408385615937568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326229) (lf 6493974571253223391252) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 792714903646765076) (lf 286727)) (node (lf 12013854883) (lf 1135020364117164039) (lf 882809985938522174) (lf 12013854883)) (node (lf 7047028805) (lf 9371954898024021098554) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 124807187562532) (lf 16175145161) (lf 16175145161))) (node (node (lf 1646761) (lf 3359063) (lf 8560036932408750424090) (lf 1646761)) (node (lf 15906250917) (lf 1135030260460388448) (lf 15906250917) (lf 15906250917)) (node (lf 62128917192783) (lf 9371909873022863589454) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 118759873077336) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 3359103) (lf 846773497975144484) (lf 10403111059)) (node (lf 105015777091763) (lf 125351037141044) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384969) (lf 9298167939321234718810) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 1153003977374351372) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797013) (lf 918836583665713159) (lf 103365904826416) (lf 10805797013)) (node (lf 4228325409) (lf 8486466144289054965814) (lf 4228325409) (lf 4228325409)) (node (lf 843875) (lf 1022413882368851988) (lf 843875) (lf 843875)) (node (lf 17249067199) (lf 7231844330904412749838) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1204363) (lf 3522871) (lf 1153025968144105492) (lf 1204363)) (node (lf 6912532515) (lf 126450682986501) (lf 140752253911108) (lf 6912532515)) (node (lf 6107521035) (lf 8855365009061525962828) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 1022421580158320678) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 3375457) (lf 1153029267081691162) (lf 11476885643)) (node (lf 4228259879) (lf 1135033558256893957) (lf 4228259879) (lf 4228259879)) (node (lf 6107603027) (lf 9298239990318203011150) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014896) (lf 1130522266477199422) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777027746147745798) (lf 112155286732805) (lf 1153025969217847332) (lf 10256777027746147745798)) (node (lf 9076653869361651826838) (lf 1035951066443415604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 9298194964217533874272) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248985321) (lf 8560027917512914272268) (lf 17248985321) (lf 17248985321))) (node (node (lf 12684796045) (lf 1135009369000722437) (lf 972874282441506864) (lf 12684796045)) (node (lf 14161600707) (lf 9298185933928534933558) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 140754333892628) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195139) (lf 1153022669206519822) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1153011674626949142) (lf 1105927)) (node (lf 7046766629) (lf 1008923973335646294) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 9298122895628379537484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 1022421580829409328) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593089371192508422) (lf 3228009) (lf 8560081971703559094304) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 1008906378532012084) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486623812) (lf 1135030259721961556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023669) (lf 124809065988176) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 125353386082356) (lf 846777896155938854) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 8486340043499488362550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114603735) (lf 124809066274904) (lf 17114603735) (lf 17114603735)) (node (lf 2056315) (lf 882808890453426188) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 963882479503720524) (lf 990896383974686776) (lf 1319063)) (node (lf 918844288368394372) (lf 927843783457488954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 124807187480602) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260685) (lf 990910674807488526) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598057) (lf 3457357) (lf 1153025968278323222) (lf 598057)) (node (lf 483371) (lf 1080983766262743130) (lf 483371) (lf 483371)) (node (lf 44535523106831) (lf 9298194953222417596492) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 101161714188344) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 3424627) (lf 891800692518862880) (lf 10805715087)) (node (lf 31339638579221) (lf 1035940071326974004) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 8486511197877514797142) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 846754804666581004) (lf 2007157) (lf 2007157))) (node (node (lf 1270046982567772170) (lf 927841587722567734) (lf 1153030367398641702) (lf 1270046982567772170)) (node (lf 4228341815) (lf 8043708257722201391158) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 1044959917515800588) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224719069) (lf 1153040261258608652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830169) (lf 1144026464464650316) (lf 1044939579771912254) (lf 6509830169)) (node (lf 118211393151171) (lf 8043744288718243676218) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243881) (lf 124807187529760) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 990893083023835156) (lf 286739)) (node (lf 55528894308389) (lf 117656804573268) (lf 1153029269497610302) (lf 55528894308389)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 1022425978070679588) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3178841) (lf 990888685379911706) (lf 1812045835)) (node (lf 12684927117) (lf 1144037459715145824) (lf 12684927117) (lf 12684927117)) (node (lf 62127843418185) (lf 8855419053356566134862) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 15235514556) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 3473791) (lf 1153018272636338212) (lf 14161240211)) (node (lf 105015777091735) (lf 981902372551442484) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905540248) (lf 9298185953719744233562) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023639) (lf 846764700271378444) (lf 2023639) (lf 2023639))) (node (node (lf 10403094669) (lf 102263507550266) (lf 140750106263600) (lf 10403094669)) (node (lf 175926021652528) (lf 8412697182392592056374) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892579) (lf 1022421578950361108) (lf 1892579) (lf 1892579)) (node (lf 17249067261) (lf 738668409583337486) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597587) (lf 3277113) (lf 1153029266679037972) (lf 1597587)) (node (lf 819747502366670982) (lf 131950321729620) (lf 140750776565830) (lf 819747502366670982)) (node (lf 13758980235) (lf 981896874993287244) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 91266109538342) (lf 1958115) (lf 1958115))) (node (node (lf 1206973497100812292) (lf 3514795) (lf 1153040262198132762) (lf 1206973497100812292)) (node (lf 2886000655) (lf 1144040757645852679) (lf 2886000655) (lf 2886000655)) (node (lf 6107586579) (lf 1080981565829988436) (lf 6107586579) (lf 6107586579)) (node (lf 1153054011597586608) (lf 124807723745348) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12282159251) (lf 113258623778868) (lf 120957285564452) (lf 12282159251)) (node (lf 31339772813353) (lf 1035953265466703924) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853197) (lf 9372081019704308629600) (lf 14832853197) (lf 14832853197)) (node (lf 16443580601) (lf 6789194529629104635916) (lf 16443580601) (lf 16443580601))) (node (node (lf 846764701211852940) (lf 1144016568389681157) (lf 990910677089189936) (lf 846764701211852940)) (node (lf 55530505150531) (lf 9372026953419035902006) (lf 55530505150531) (lf 55530505150531)) (node (lf 134705543946405) (lf 103364160151574) (lf 134705543946405) (lf 134705543946405)) (node (lf 3514795) (lf 120958896685070) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3457347) (lf 747680006884605974) (lf 581639)) (node (lf 11342766245) (lf 1080981567239487574) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531337228) (lf 8855419052257054507084) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177957) (lf 1022435874480783408) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 3391851) (lf 1153022670414479392) (lf 1187857)) (node (lf 3691421747) (lf 1144014369366392884) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 1144039658134208596) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007219) (lf 17181728848) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 131950455947316) (lf 8560118003799113007142) (lf 10805780631)) (node (lf 105016045559963) (lf 7600977392753112088630) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698602703) (lf 738667312957390860) (lf 14698602703) (lf 14698602703)) (node (lf 1007675) (lf 7231979437793722482700) (lf 1007675) (lf 1007675))) (node (node (lf 10403111055) (lf 1008918475777507404) (lf 1153029269094957112) (lf 10403111055)) (node (lf 1026932878649892996) (lf 8412643141396086767674) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 1022425977399590938) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244303) (lf 5682272796012252938260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253511) (lf 3440975) (lf 972859988790345750) (lf 1253511)) (node (lf 1532075) (lf 1144034160575987717) (lf 1532075) (lf 1532075)) (node (lf 12322920481182758551566) (lf 9372081008709192351820) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 1044959920468590648) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 3252619) (lf 120957017128992) (lf 11879587985)) (node (lf 11363716797751741530132) (lf 113255335444532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116066455) (lf 8486529212276024311894) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 5903624713299868942348) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404369013426299748362) (lf 981884783385329718) (lf 140752253665318) (lf 10404369013426299748362)) (node (lf 8523341879) (lf 9298086854736732602422) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401054597152) (lf 1022405085873045518) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445872513900345131196) (lf 846758103335731214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319057) (lf 113258758045774) (lf 972886383780364358) (lf 1319057)) (node (lf 7896134315035445444742) (lf 8855401027962940342330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960214593576) (lf 882793496149786656) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3244315) (lf 6125057704176870785044) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 103364025778196) (lf 1138821)) (node (lf 11342749859) (lf 119855827861588) (lf 990910678028714046) (lf 11342749859)) (node (lf 15638012101) (lf 9298239979323086733370) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1022435873675477028) (lf 909411) (lf 909411))) (node (node (lf 2885804043) (lf 3342681) (lf 855787293628678170) (lf 2885804043)) (node (lf 1062952877965000868) (lf 1135032459349426276) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62128917192777) (lf 8486511193479468286030) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 17181728956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801155093) (lf 100064618266629) (lf 855787294299766820) (lf 46732801155093)) (node (lf 135802102669463) (lf 1144031961552699444) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558312547386998810) (lf 9371981937213971415130) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 16577781975) (lf 8560009903114404757516) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328845) (lf 981886982274367546) (lf 1153025970023153712) (lf 14832328845)) (node (lf 175925618933792) (lf 9371927874227233570870) (lf 175925618933792) (lf 175925618933792)) (node (lf 59930430971973) (lf 1022425976996937748) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249067233) (lf 990883187016384526) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 106501) (lf 3391803) (lf 1153040261795479572) (lf 106501)) (node (lf 1035927981061849222) (lf 138547391594580) (lf 1153049061244076102) (lf 1035927981061849222)) (node (lf 14698504387) (lf 1080976068271833164) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 1044959919260631078) (lf 1859787) (lf 1859787))) (node (node (lf 1155211) (lf 3506533) (lf 7010501426313609642016) (lf 1155211)) (node (lf 11142112670088564097038) (lf 1144046255673950320) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 14698569923) (lf 1026940568519524436) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 140752723673156) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 9060384820) (lf 140752253648932) (lf 1253401)) (node (lf 3825639449) (lf 1144040757645852724) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 9372026978707803340900) (lf 16980386013) (lf 16980386013)) (node (lf 17248755897) (lf 7969786150348663422988) (lf 17248755897) (lf 17248755897))) (node (node (lf 990895282450497676) (lf 927853682350473292) (lf 1153049059767681072) (lf 990895282450497676)) (node (lf 55531042086981) (lf 7896125300132025040954) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 1022435872735952918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211529) (lf 1153025967741452302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3260741) (lf 846777895082197014) (lf 1630343)) (node (lf 11879653541) (lf 1135024762902249558) (lf 11879653541) (lf 11879653541)) (node (lf 1062970472097464516) (lf 8855446073854818779212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484325) (lf 140752723509296) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 3375473) (lf 120958896832544) (lf 5435957263)) (node (lf 3691405347) (lf 1035930175722176564) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419557713788998) (lf 1135039055815114836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 140752723837016) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 138547525812276) (lf 140750106181670) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 8265060179407863906358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794255) (lf 103363489062924) (lf 1794255) (lf 1794255)) (node (lf 2056379) (lf 7305793435686459179020) (lf 2056379) (lf 2056379))) (node (node (lf 1269903) (lf 1035940073407561804) (lf 1044956072177893432) (lf 1269903)) (node (lf 56630151012419) (lf 9371873833230728282170) (lf 56630151012419) (lf 56630151012419)) (node (lf 8781695141208057757862) (lf 1044959918455324698) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253509) (lf 3211601) (lf 1153040261929697302) (lf 1253509)) (node (lf 11879669925) (lf 1026943867054456839) (lf 11879669925) (lf 11879669925)) (node (lf 13893165199) (lf 1080977167783460942) (lf 13893165199) (lf 13893165199)) (node (lf 909391) (lf 124807321976894) (lf 909391) (lf 909391))) (node (node (lf 1812111379) (lf 3219847) (lf 140752253616160) (lf 1812111379)) (node (lf 34638441930791) (lf 1026933971449659444) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 9298194958719975735382) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007269) (lf 666609716033650700) (lf 2007269) (lf 2007269))) (node (node (lf 1794203) (lf 1035927978913873974) (lf 7305739412282139934768) (lf 1794203)) (node (lf 8523341883) (lf 1008906378532257846) (lf 8523341883) (lf 8523341883)) (node (lf 17248821465) (lf 124804099866638) (lf 17248821465) (lf 17248821465)) (node (lf 2089087) (lf 1153002877996924942) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 981897977524863054) (lf 14765490256) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8412697184591615311930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 124809335013408) (lf 16175145191) (lf 16175145191)) (node (lf 3244321) (lf 7305649324896429572116) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 846773496901402644) (lf 548869)) (node (lf 11476967587) (lf 1080977169192976462) (lf 127558114312296) (lf 11476967587)) (node (lf 7047028807) (lf 8486511182484352008250) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 1022413883442593828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1646737) (lf 3424597) (lf 1153011674895384602) (lf 1646737)) (node (lf 12684976269) (lf 1135030259721961477) (lf 12684976269) (lf 12684976269)) (node (lf 44535523155985) (lf 8412679181188222074958) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 124807858847814) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3473789) (lf 7231871364596804927524) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 117653516222516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 8412724223781565628506) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 1144014369970962486) (lf 855787295105073200) (lf 14698373275)) (node (lf 17114325175) (lf 8043744286519220420662) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214430691488) (lf 1022405086275698708) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 14093884496544902529086) (lf 6051252710184853962766) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204359) (lf 3408183) (lf 7231979442191768993812) (lf 1204359)) (node (lf 3691323431) (lf 125353251864660) (lf 8560181070686570725444) (lf 3691323431)) (node (lf 6107537483) (lf 8043708269816829296716) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 1022413883576811558) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 3490139) (lf 140750106083354) (lf 10403045515)) (node (lf 3288686631) (lf 1080990361923141637) (lf 3288686631) (lf 3288686631)) (node (lf 101553901350691461164236816) (lf 9371972923417646891086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419347121) (lf 124807321092158) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83572884127876) (lf 100064484048948) (lf 855774094523088932) (lf 83572884127876)) (node (lf 9076653869361651925158) (lf 1135026961187029044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 9298185957018279116896) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249001657) (lf 7231862344203410636812) (lf 17249001657) (lf 17249001657))) (node (node (lf 12684894349) (lf 1035930177802911802) (lf 1153029268558086192) (lf 12684894349)) (node (lf 13624713411) (lf 9371954895824997842998) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 1044959918052671508) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1157564759124345056) (lf 990888684574605326) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1220741) (lf 3350935) (lf 846764700942467094) (lf 1220741)) (node (lf 7046766631) (lf 139647037456468) (lf 140753058463824) (lf 7046766631)) (node (lf 42336231399437) (lf 8412679180088710447180) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 124807187660848) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3539303) (lf 7305703374689027883040) (lf 1171471)) (node (lf 925745) (lf 1144052852877934716) (lf 925745) (lf 925745)) (node (lf 48933972254741) (lf 1026943867054456916) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 1044959921408114758) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 123154362794036) (lf 990888686185218086) (lf 2214797333)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 17114603739) (lf 9372081028500401651824) (lf 17114603739) (lf 17114603739)) (node (lf 1108019664322756792) (lf 8560117989505461846028) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1319067) (lf 112159246417996) (lf 140750106329144) (lf 1319067)) (node (lf 125907571876035) (lf 8855355991966666555450) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1022413882771505178) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178765) (lf 1153030365788028942) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598033) (lf 3260743) (lf 120958896750614) (lf 598033)) (node (lf 15637881001) (lf 1035947767908483077) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097415308) (lf 9298185946023162839116) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941709) (lf 1022421581366280248) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 3506545) (lf 1153025968949411872) (lf 5436088337)) (node (lf 12550824099) (lf 963882476215304244) (lf 12550824099) (lf 12550824099)) (node (lf 16577667287) (lf 8855419057754612645974) (lf 16577667287) (lf 16577667287)) (node (lf 1859763) (lf 140753059471464) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 837769595174993974) (lf 1153025969352065062) (lf 1269787)) (node (lf 16980091067) (lf 9371864823832450269238) (lf 16980091067) (lf 16980091067)) (node (lf 2089167) (lf 124803965648908) (lf 2089167) (lf 2089167)) (node (lf 208915598884972) (lf 1044912086343876620) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1564815) (lf 1135019265209892940) (lf 104466221760574) (lf 1564815)) (node (lf 98531217821735768226848774) (lf 1080966172667183162) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 1022413883174158368) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162391) (lf 6789122476433113088020) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 990888684977258516) (lf 548871)) (node (lf 8338730055520019054755) (lf 1135020364855738446) (lf 7969876249829001691198) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 8486529196882861523002) (lf 5973352521) (lf 5973352521)) (node (lf 16175145129) (lf 1022421580024102948) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793767374980) (lf 3424599) (lf 1153012774407028762) (lf 7379454317793767374980)) (node (lf 12685025421) (lf 1144037459110920197) (lf 12685025421) (lf 12685025421)) (node (lf 53331750412305) (lf 8265123242996786741326) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 124809066807384) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 3383707) (lf 792723699739787300) (lf 12013723795)) (node (lf 101717107957927) (lf 131948912214068) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384921) (lf 9371954915616207143002) (lf 14564384921) (lf 14564384921)) (node (lf 13798732086115580952630) (lf 846761401736445964) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10805797005) (lf 918836587625283642) (lf 972880885416919088) (lf 10805797005)) (node (lf 4228259873) (lf 9298122883533751631926) (lf 4228259873) (lf 4228259873)) (node (lf 811075) (lf 1022418280415428628) (lf 811075) (lf 811075)) (node (lf 17114783935) (lf 720654011073822734) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1335435) (lf 3178809) (lf 882786896194338836) (lf 1335435)) (node (lf 6912663591) (lf 126452763508820) (lf 1153049061109858372) (lf 6912663591)) (node (lf 13893214411) (lf 9298086866831360507980) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 1130507971215212582) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3408225) (lf 1153030366593335322) (lf 13624369291)) (node (lf 3288653839) (lf 1135033558861054054) (lf 3288653839) (lf 3288653839)) (node (lf 6107619411) (lf 9372026966613175435342) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 140752723623998) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517546404981246148614) (lf 112159112134708) (lf 7305793448880598712356) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1080987063388209204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 9371981940512506298464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248985305) (lf 1153011673955860492) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832279693) (lf 1135009369605242938) (lf 120958090870832) (lf 14832279693)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 1022405086409916438) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227907) (lf 855787292823371790) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122887) (lf 3473729) (lf 6494001593950499291158) (lf 122887)) (node (lf 3825606697) (lf 1026938371845161046) (lf 3825606697) (lf 3825606697)) (node (lf 12248998395249496195084) (lf 9371909871923351961676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 1022424879364341808) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956875) (lf 3309929) (lf 1153018272367902752) (lf 9731956875)) (node (lf 16174686353) (lf 1026920777309929524) (lf 16174686353) (lf 16174686353)) (node (lf 12544182333624451366932) (lf 1144037459110920276) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056437) (lf 15235514448) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 126450682724357) (lf 7010591501604692099110) (lf 5972959257)) (node (lf 11585104751532957843482) (lf 8855274924974350483510) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843415) (lf 1022395190134030348) (lf 1843415) (lf 1843415)) (node (lf 1024123) (lf 103363488907276) (lf 1024123) (lf 1024123))) (node (node (lf 12819112079) (lf 981896874993221637) (lf 8560145035292481929272) (lf 12819112079)) (node (lf 8412634141899923931268) (lf 7896134307331279798330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 1022421579353014298) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326221) (lf 1153040261392826382) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 1153029266813255702) (lf 79791760605869320014184452)) (node (lf 352267) (lf 1080983766396960858) (lf 352267) (lf 352267)) (node (lf 43435743043599) (lf 9371981929517390020684) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 124806918438968) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 3473779) (lf 7969885240535582031904) (lf 11879456911)) (node (lf 29140480991253) (lf 1080976068271767604) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134471) (lf 8855446079352376918102) (lf 14430134471) (lf 14430134471)) (node (lf 8389566565) (lf 7231763265011608305676) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270064574753816586) (lf 927841587856785462) (lf 140748629082150) (lf 1270064574753816586)) (node (lf 516155) (lf 8265069186607118663734) (lf 516155) (lf 516155)) (node (lf 193520556769360) (lf 140752723214348) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304224653533) (lf 140752253452300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830161) (lf 1144026463994478599) (lf 140750240579646) (lf 6509830161)) (node (lf 127007486173379) (lf 8265105217603160948794) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 1022421579755667488) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326231) (lf 990879888884105236) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3359023) (lf 1153022669609173012) (lf 548883)) (node (lf 10773132748219717271556) (lf 119852807913477) (lf 1153030369009254462) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 8855473085556978401338) (lf 14564270279) (lf 14564270279)) (node (lf 1007725) (lf 90166597910564) (lf 1007725) (lf 1007725))) (node (node (lf 2885787659) (lf 3211609) (lf 8560081968405024210970) (lf 2885787659)) (node (lf 15906349221) (lf 1035953267547095140) (lf 15906349221) (lf 15906349221)) (node (lf 62128917192781) (lf 9298140911126400680014) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 127555966140515) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 990893084097576996) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1026938369496236084) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 9371972930014716657754) (lf 1794139) (lf 1794139)) (node (lf 2023607) (lf 7010483400919983849484) (lf 2023607) (lf 2023607))) (node (node (lf 12684845205) (lf 102263641767994) (lf 7231979457584931782704) (lf 12684845205)) (node (lf 175926021652512) (lf 8486484158687564480566) (lf 175926021652512) (lf 175926021652512)) (node (lf 1859779) (lf 1130507970007253012) (lf 1859779) (lf 1859779)) (node (lf 141304359002353) (lf 1153011674090078222) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597603) (lf 3309881) (lf 1153030366190682132) (lf 1597603)) (node (lf 1035920284480454790) (lf 131948912214023) (lf 8560262136579375169606) (lf 1035920284480454790)) (node (lf 13893198019) (lf 1008918473160163404) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 124805710479398) (lf 2056431) (lf 2056431))) (node (node (lf 9887797105876965343236) (lf 3375461) (lf 140752253567002) (lf 9887797105876965343236)) (node (lf 4228210703) (lf 1144040758250029158) (lf 4228210703) (lf 4228210703)) (node (lf 14698602707) (lf 1135024762163740756) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 1022435875822960708) (lf 974965) (lf 974965))) (node (node (lf 118209782145171) (lf 113258757996596) (lf 140748494864420) (lf 118209782145171)) (node (lf 3825655849) (lf 1135032458745249844) (lf 3825655849) (lf 3825655849)) (node (lf 16980353243) (lf 9298194966416557129828) (lf 16980353243) (lf 16980353243)) (node (lf 16443449529) (lf 846773496364531724) (lf 16443449529) (lf 16443449529))) (node (node (lf 990879889287708812) (lf 1144016568860000314) (lf 8560262124484747264048) (lf 990879889287708812)) (node (lf 55531042021443) (lf 9372080996614564446262) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 1022424877619511318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 140750105985038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3178821) (lf 1153012774138593302) (lf 1171591)) (node (lf 11879653543) (lf 1080981565829988359) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849541) (lf 9298140910026889052236) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517101) (lf 124809335144496) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 3457387) (lf 855787294031331360) (lf 1140973581)) (node (lf 3959857203) (lf 918836583665713204) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1080990361923141716) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 17181925456) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 138546787024901) (lf 855787294433984550) (lf 12416393367)) (node (lf 105015911276699) (lf 918834385179476022) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114554583) (lf 1022408384273760268) (lf 17114554583) (lf 17114554583)) (node (lf 2072827) (lf 7969849200743446724620) (lf 2072827) (lf 2072827))) (node (node (lf 12819062935) (lf 1026932874152804428) (lf 1153030368606601272) (lf 12819062935)) (node (lf 1630279) (lf 8486430117691059191866) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 124804905173018) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260687) (lf 5903633724897170210836) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384583) (lf 3457359) (lf 120956346040342) (lf 1384583)) (node (lf 1400971) (lf 1144034161046044762) (lf 1400971) (lf 1400971)) (node (lf 12322920480632667160590) (lf 963883575726997582) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 909415) (lf 140752723574840) (lf 909415) (lf 909415))) (node (node (lf 792721505079378060) (lf 3277175) (lf 140748226428960) (lf 792721505079378060)) (node (lf 11363716796102272647188) (lf 963883575726948404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076770979996205891734) (lf 9298185951520720978006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 6051198665889813790732) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269907) (lf 1008906381149601846) (lf 1153049059096592422) (lf 1269907)) (node (lf 1040447) (lf 9371873831031705026614) (lf 1040447) (lf 1040447)) (node (lf 15101305049) (lf 103363623280654) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345000124) (lf 7231790287708884205582) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1843361) (lf 963883579015348302) (lf 120959568150598) (lf 1843361)) (node (lf 8486430125394151096454) (lf 9298122885732774887482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 1022425977802244128) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277083) (lf 846766899831537684) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 972880883537870868) (lf 1204357)) (node (lf 15369281699) (lf 123151745449989) (lf 1153040264614051902) (lf 15369281699)) (node (lf 15638143177) (lf 9372026955618059157562) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 124809335046180) (lf 909387) (lf 909387))) (node (node (lf 2885902347) (lf 3359067) (lf 103364428431386) (lf 2885902347)) (node (lf 1062946280492531852) (lf 1135032459483644004) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192721) (lf 8855446074954330406990) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 17181409403) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182836929063844724740) (lf 131950455947269) (lf 103365099520036) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 1008926169741606964) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388194831515674) (lf 9298239996915272777818) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781943) (lf 1153009474932572172) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832607387) (lf 981886982408585274) (lf 7305793455477668479024) (lf 14832607387)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 81370504888340) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249050865) (lf 1153012773601722382) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 172037) (lf 3440955) (lf 140752253517844) (lf 172037)) (node (lf 1384489) (lf 138547525812308) (lf 120960775290960) (lf 1384489)) (node (lf 14698504331) (lf 1135019264605585484) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 140752723427366) (lf 1859755) (lf 1859755))) (node (node (lf 13758472331) (lf 3408231) (lf 1153011675298037792) (lf 13758472331)) (node (lf 11142328850567661961254) (lf 1144046255808168048) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14698569875) (lf 1035947767908483156) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 140754334285892) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 117656670355508) (lf 6789194543922755797030) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 1135039055815114804) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353229) (lf 9372081021903331885156) (lf 16980353229) (lf 16980353229)) (node (lf 15638143161) (lf 990888684440387596) (lf 15638143161) (lf 15638143161))) (node (node (lf 990895282853150860) (lf 927853682484691020) (lf 855787295641944120) (lf 990895282853150860)) (node (lf 97926090784102505085681668) (lf 8043699252721969889338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 124809334931478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227913) (lf 7305793436785970806798) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3293509) (lf 828744800177422358) (lf 204807)) (node (lf 12416524453) (lf 1144031962157006934) (lf 12416524453) (lf 12416524453)) (node (lf 990904631520952460) (lf 9298167931624653324364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906676941) (lf 140749300523056) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 3408241) (lf 140750106132512) (lf 2214731789)) (node (lf 3691405331) (lf 1135009369000722484) (lf 3691405331) (lf 3691405331)) (node (lf 12618104419557713788950) (lf 1144046255204073556) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056419) (lf 140754334449752) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 139646432870405) (lf 7231979452087373643814) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 8412634131997808754742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089179) (lf 1022421578413490188) (lf 2089179) (lf 2089179)) (node (lf 2072701) (lf 990899679556829196) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 1035940073541779532) (lf 140752253812792) (lf 1564827)) (node (lf 56630687948871) (lf 963872580610719802) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 140752723329050) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227925) (lf 1153003977911222292) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384581) (lf 3244369) (lf 140752253534230) (lf 1384581)) (node (lf 12685025451) (lf 1026943869403299936) (lf 12685025451) (lf 12685025451)) (node (lf 131405532684431) (lf 1135020364117213262) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 107764756799556) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3375485) (lf 1153049058693939232) (lf 5570207763)) (node (lf 34638441930775) (lf 1035941170838618164) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348761) (lf 9371981935014948159574) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549861) (lf 990873291277369356) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 1080963975187660854) (lf 828759093828583472) (lf 12550627475)) (node (lf 8523341879) (lf 1026920777310175286) (lf 8523341879) (lf 8523341879)) (node (lf 15101272225) (lf 124809334865934) (lf 15101272225) (lf 15101272225)) (node (lf 1720444884832141422) (lf 846759202847375374) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2617548835) (lf 1008919575154917454) (lf 17181409360) (lf 2617548835)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1044959918857977888) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277089) (lf 8560027921910960783380) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 7010555462912068419604) (lf 90119)) (node (lf 12013838499) (lf 1080977169327194190) (lf 17181671612) (lf 12013838499)) (node (lf 5436416069) (lf 8855446063959214129210) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 1022418281489170468) (lf 15638241481) (lf 15638241481))) (node (node (lf 1384601) (lf 3473749) (lf 6494001596149522546714) (lf 1384601)) (node (lf 12685025445) (lf 1135030260326170720) (lf 12685025445) (lf 12685025445)) (node (lf 53331750412361) (lf 8855401038958056620110) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 12617277520) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 3506557) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 119852807913524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210304249880) (lf 8486511200076538052698) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798679) (lf 846759202713157644) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 918836583665713157) (lf 882808892869345328) (lf 12550627467)) (node (lf 139650796044470) (lf 8265105215404137693238) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859683) (lf 1022407285298987028) (lf 1859683) (lf 1859683)) (node (lf 17249067255) (lf 6493974567954688507918) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1335431) (lf 3424567) (lf 990896381558767636) (lf 1335431)) (node (lf 6912548903) (lf 125351037140999) (lf 120959433048132) (lf 6912548903)) (node (lf 6107553867) (lf 8265069198701746569292) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 103365233893414) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 3539291) (lf 1153025968546758682) (lf 11476787339)) (node (lf 4228259883) (lf 1080990361923141639) (lf 4228259883) (lf 4228259883)) (node (lf 1728595) (lf 8855473096552094679118) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 138001460625470) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 100064618266676) (lf 7969849213937586257956) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1144034160575987764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569931) (lf 9371972933313251541088) (lf 14698569931) (lf 14698569931)) (node (lf 16577798361) (lf 7305649320498383061004) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832377997) (lf 1080966174076698682) (lf 7969885249331675054128) (lf 14832377997)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 1044916485665652756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162371) (lf 1153018271159943182) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3375425) (lf 7969714098252183502870) (lf 1351813)) (node (lf 3288670245) (lf 981902372551442439) (lf 140752254074968) (lf 3288670245)) (node (lf 59928820162629) (lf 8486466156383682871372) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194661) (lf 103365905178672) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 3178857) (lf 792721500716531744) (lf 5301739535)) (node (lf 7583703081) (lf 918834384642424884) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610133) (lf 1035951066443415636) (lf 64327403610133) (lf 64327403610133)) (node (lf 679987) (lf 140752723689542) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 125353251864628) (lf 8560081975002093977638) (lf 3825410069)) (node (lf 11584834533905444192282) (lf 8264979114614571089974) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843419) (lf 16845865059) (lf 1843419) (lf 1843419)) (node (lf 1153056760108089528) (lf 1153022669072302092) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805764239) (lf 963882476215304197) (lf 7231979461982978293816) (lf 10805764239)) (node (lf 125907840311491) (lf 9298077849736501100602) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1022418280818081818) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195149) (lf 120955809169422) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335897) (lf 3342663) (lf 140750106050582) (lf 335897)) (node (lf 1400875) (lf 1035947769988956250) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9371972922318135263308) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1130507972423172152) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 3359091) (lf 990899680899006496) (lf 5436219409)) (node (lf 12550824083) (lf 981896874993221684) (lf 12550824083) (lf 12550824083)) (node (lf 14564384919) (lf 9298140915524447191126) (lf 14564384919) (lf 14564384919)) (node (lf 1728691) (lf 5903597691702104670220) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 837769595309211702) (lf 7305793449980110340134) (lf 50031738707987)) (node (lf 2072765) (lf 927841584434233398) (lf 2072765) (lf 2072765)) (node (lf 1144037465285902542) (lf 1022435872064864268) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1711436586065756268) (lf 140746884251660) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 855771900466610318) (lf 1135019265344110668) (lf 972881985733853246) (lf 855771900466610318)) (node (lf 127007486189767) (lf 1135009369000935482) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 1022418281220735008) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211543) (lf 7231844334202947633172) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1153018271562596372) (lf 155659)) (node (lf 1351717) (lf 1144027563976278094) (lf 990899682912272446) (lf 1351717)) (node (lf 7047094345) (lf 8855464078357723643962) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 1130507971080994852) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3473751) (lf 6789194537325686030362) (lf 1138699)) (node (lf 15906349233) (lf 1144037459580928096) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434513) (lf 8412697195586731589710) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 138003206340696) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 3408255) (lf 7969786163542802956324) (lf 14161207443)) (node (lf 101717107957911) (lf 138546787287092) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 8486529214475047567450) (lf 15101272265) (lf 15101272265)) (node (lf 2089207) (lf 6051252709085342334988) (lf 2089207) (lf 2089207))) (node (node (lf 12684894363) (lf 927843786745823290) (lf 120958896963632) (lf 12684894363)) (node (lf 3825606689) (lf 9371909859828724056118) (lf 3825606689) (lf 3825606689)) (node (lf 811043) (lf 103364025933844) (lf 811043) (lf 811043)) (node (lf 17114718399) (lf 1153009475066789902) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597579) (lf 3211577) (lf 7969876226739257507860) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 126452897726548) (lf 972886377069412422) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 9371873843126332932172) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 1022424878693253158) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 140747823775770) (lf 7453250302387237781643)) (node (lf 7449485351) (lf 1135033558995271782) (lf 7449485351) (lf 7449485351)) (node (lf 5839151123) (lf 9372081009808703979598) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011731837104) (lf 140754334236734) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10256777044238889312262) (lf 112155286732807) (lf 8560172045895129923620) (lf 10256777044238889312262)) (node (lf 1515577) (lf 1135030259721961524) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 9298240000213807661152) (lf 15101305051) (lf 15101305051)) (node (lf 17248985273) (lf 846767998806310924) (lf 17248985273) (lf 17248985273))) (node (node (lf 14832607381) (lf 1135009369000722439) (lf 1044931877553176624) (lf 14832607381)) (node (lf 8338874188302428700867) (lf 9371981917422762115126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1022407285433204758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260675) (lf 103363623125006) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3522881) (lf 846767999477399574) (lf 188423)) (node (lf 7046832169) (lf 1035945570965700694) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386380) (lf 8265123241897275113548) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 96763667677232) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892706443) (lf 3342697) (lf 828750297735561248) (lf 13892706443)) (node (lf 131953274978448) (lf 1080963973643681844) (lf 131953274978448) (lf 131953274978448)) (node (lf 12544308436063486623764) (lf 1080989262411497556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 127558583386192) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 126452897726516) (lf 7231952430489609371686) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 9297996782744185028662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843407) (lf 1022405085738827788) (lf 1843407) (lf 1843407)) (node (lf 1040507) (lf 972880883000999948) (lf 1040507) (lf 1040507))) (node (node (lf 1319055) (lf 981896878013235276) (lf 1153025970560024632) (lf 1319055)) (node (lf 1026930679425286276) (lf 8043708259921224646714) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288199) (lf 1130507970409906202) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162383) (lf 140752253468686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1106053) (lf 3359055) (lf 891795194960723990) (lf 1106053)) (node (lf 3959775267) (lf 1135026961791287386) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758551622) (lf 9298239989218691383372) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 925807) (lf 1022435875017654328) (lf 925807) (lf 925807))) (node (node (lf 10805715085) (lf 3506547) (lf 1153030366995988512) (lf 10805715085)) (node (lf 31339638464533) (lf 1135019264605519924) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 639588118269378572) (lf 8389566549) (lf 8389566549))) (node (node (lf 1270064576834265106) (lf 963870384875814966) (lf 8560262118987189125158) (lf 1270064576834265106)) (node (lf 8523341883) (lf 8412643139197063512118) (lf 8523341883) (lf 8523341883)) (node (lf 193520556769312) (lf 140754333827084) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304224522429) (lf 1153049057351761932) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1297089471455625232) (lf 1144026464598868044) (lf 120959433932868) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 8412679170193105797178) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 1130507970812559392) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162395) (lf 8560009907512451268628) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3408175) (lf 855787293226024980) (lf 548899)) (node (lf 10773348921001831055364) (lf 119855693643860) (lf 120959030394942) (lf 10773348921001831055364)) (node (lf 15638012103) (lf 9298194943326812946490) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 124805576261668) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 3227993) (lf 1153018271965249562) (lf 5033271307)) (node (lf 15906349197) (lf 1035953267681312868) (lf 15906349197) (lf 15906349197)) (node (lf 53331750395921) (lf 9371927887421373104206) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 127558584074344) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 3539327) (lf 8560118002699601379364) (lf 1220629)) (node (lf 101717107859607) (lf 1080981565829988404) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558312547387064394) (lf 8855473103149164445786) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114783975) (lf 7231844329804901122060) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328853) (lf 963872583764852794) (lf 855780691592855600) (lf 14832328853)) (node (lf 175926021586976) (lf 8855419040162426601526) (lf 175926021586976) (lf 175926021586976)) (node (lf 1859747) (lf 1022424877485293588) (lf 1859747) (lf 1859747)) (node (lf 141304359002337) (lf 846767998940528654) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7158066364012550996100) (lf 3326265) (lf 120956211822612) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 131950455947348) (lf 1153040265150922822) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 1026932871938080844) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 1022435873809694758) (lf 1958091) (lf 1958091))) (node (node (lf 1207006482449645572) (lf 3424613) (lf 1153049058291286042) (lf 1207006482449645572)) (node (lf 4228177935) (lf 1135039056419192944) (lf 4228177935) (lf 4228177935)) (node (lf 14430134467) (lf 1144031961552699476) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 124809335308356) (lf 958563) (lf 958563))) (node (node (lf 14429905047) (lf 8926167092) (lf 8560262117887677497380) (lf 14429905047)) (node (lf 3825655833) (lf 1144039658134208564) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218701) (lf 9371981942711529554020) (lf 139103322218701) (lf 139103322218701)) (node (lf 17248887001) (lf 7231916387398939181068) (lf 17248887001) (lf 17248887001))) (node (node (lf 990895282853200020) (lf 1144016568389681159) (lf 1153040263674527792) (lf 990895282853200020)) (node (lf 55530505183301) (lf 7600977394952135344186) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1022425977131155478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3383707) (lf 855761999895183374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3195205) (lf 846773497035620374) (lf 1237127)) (node (lf 12416524455) (lf 1080981567373705302) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 9371927886321861476428) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177933) (lf 1044959919931719728) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 3506539) (lf 103364831084576) (lf 2214731791)) (node (lf 3557187619) (lf 102260219002932) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1135033558256894036) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 124809335472216) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 138547391594548) (lf 103365233737766) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 7896125297933001785398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794263) (lf 1022413881831981068) (lf 1794263) (lf 1794263)) (node (lf 2089211) (lf 990896381021896716) (lf 2089211) (lf 2089211))) (node (node (lf 1269911) (lf 1026932874287022156) (lf 120958627741752) (lf 1269911)) (node (lf 47834058006599) (lf 8855364999165921312826) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 1022435873004388378) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326223) (lf 6789077440436839301140) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646727) (lf 3490127) (lf 140747555340310) (lf 1646727)) (node (lf 12550758563) (lf 1144034160575987719) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 981897974504915022) (lf 13893198023) (lf 13893198023)) (node (lf 8523735119) (lf 140754334187576) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 3449251) (lf 1153040262600785952) (lf 1204243)) (node (lf 1499191) (lf 981897974504865844) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9371972927815693402198) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 6493920523659648335884) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269899) (lf 1026920779524898870) (lf 846777896827027504) (lf 1269899)) (node (lf 4228341815) (lf 963870381587464246) (lf 4228341815) (lf 4228341815)) (node (lf 17248821469) (lf 1022424877082640398) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513899808129212) (lf 666610815545278478) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15100813465) (lf 981897974504865797) (lf 140750777450566) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 9371909862027747311674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257893) (lf 124805307826208) (lf 15638257893) (lf 15638257893)) (node (lf 3178785) (lf 7010501419716539875348) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 120958896734228) (lf 1335429)) (node (lf 15369314469) (lf 123154228576340) (lf 140752253861950) (lf 15369314469)) (node (lf 1044953874296258756) (lf 9372080998813587701818) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 909355) (lf 1044959919126413348) (lf 909355) (lf 909355))) (node (node (lf 5033385995) (lf 3391835) (lf 972880883940524058) (lf 5033385995)) (node (lf 1062952877965000844) (lf 1144039658604183652) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 101553310987325458780586000) (lf 9298167932724164952142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363505) (lf 17181925564) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182981044251920580612) (lf 138547391594503) (lf 120958896865316) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 1026940568519524404) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853203) (lf 9372026973210245202010) (lf 14832853203) (lf 14832853203)) (node (lf 16577650871) (lf 6125057699778824273932) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805747853) (lf 1008908580172857402) (lf 882802289357127728) (lf 10805747853)) (node (lf 4765294659) (lf 8486511180285328752694) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 124804502519828) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249050849) (lf 6789194530728616263694) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 303109) (lf 3473723) (lf 1153049057888632852) (lf 303109)) (node (lf 2751782949) (lf 139646433132549) (lf 1044953867785797712) (lf 2751782949)) (node (lf 1679437) (lf 1144026463994544204) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 140754334040102) (lf 2056395) (lf 2056395))) (node (node (lf 1187981) (lf 3424615) (lf 6789149504627947126816) (lf 1187981)) (node (lf 11142328850567661961230) (lf 1144052852273938437) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 981902380672499858) (lf 1080983764853276756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974931) (lf 124807857963078) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 117656804573236) (lf 846773498109362214) (lf 2214797335)) (node (lf 12416639145) (lf 1144046255204073524) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520908) (lf 9298240003512342544486) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1153056760913527000) (lf 1153018271025725452) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805797015) (lf 112155823800325) (lf 103366441697336) (lf 10805797015)) (node (lf 97926681079912863791333380) (lf 8265060181606887161914) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 140752723296278) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 882783597659455502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204805) (lf 3342661) (lf 1153022669743390742) (lf 204805)) (node (lf 15637749925) (lf 1008926172358901850) (lf 15637749925) (lf 15637749925)) (node (lf 1062962225558880396) (lf 9371954907919625748556) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941733) (lf 140754334122032) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 3441009) (lf 7231979448788838760480) (lf 3288473613)) (node (lf 12550856883) (lf 1144016568389681204) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 1144052852273938516) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 127558584336488) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 139646903238708) (lf 7305766428382346068006) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 8486421108292781178934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114521807) (lf 1022424876948422668) (lf 17114521807) (lf 17114521807)) (node (lf 1711436586065756268) (lf 1153029266142167052) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819030159) (lf 1080976069681348684) (lf 1153049060304551992) (lf 12819030159)) (node (lf 98530627489893313900199942) (lf 981886979388637242) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 140754333941786) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277077) (lf 846761402273316884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646725) (lf 3260753) (lf 1153049058022850582) (lf 1646725)) (node (lf 11879669901) (lf 1035951068658057312) (lf 11879669901) (lf 11879669901)) (node (lf 1071970524325265550) (lf 1144027563506171982) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114734831) (lf 124807724630084) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 3391869) (lf 6494001601647080685604) (lf 1812127763)) (node (lf 31339772698647) (lf 1080977167783411764) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 9298239994716249522262) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1135007170581987382) (lf 990893084902883376) (lf 14698111123)) (node (lf 12819325111) (lf 1080963973643927606) (lf 12819325111) (lf 12819325111)) (node (lf 17248821409) (lf 140752723230734) (lf 17248821409) (lf 17248821409)) (node (lf 14093884496544902529086) (lf 1153003977508569102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2885984291) (lf 1008919575289135182) (lf 120960776110168) (lf 2885984291)) (node (lf 4899528773) (lf 8855419042361449857082) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 140752723378208) (lf 15638257865) (lf 15638257865)) (node (lf 3326241) (lf 1153011674492731412) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p39178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e3c65184270f0a243c480889f24b233429c7d38f0c6a1b5436693910e861d04306860b0bf61abc54e8a9b27264e56166808ca7272a743ac863f0c6a14442868ee303ca06c429f847f08be0e8c1fb53918c6a1abc161832f0eae34f43ad8c1106de1d6468986350d5217ec69a86710f06495692a8392a71f1d5c69e875b18224e361b78eaea7170584046475fa4b61bbc30b875ea71312d41d583f2a6cb4d942968643097a12ec13a938784e200da9c2c17924c30d84930538385ce0b9498c538190862144453537f8eae1c5c3418790a50b4a1444e426f84de08523c1c7510f05223647b888c90ef22cc43b537d90a2210a9bdc82926f3238c46052e78c4e4b9c41f52e18ea60de4970478386de1e0a9bbc3f10bad4dd648588390eff1d3c3bf86c106914dce456856ea6e34a2447e536f8ea60dac970536d895a145a9b5c3dd1d8d4da648088ac90df23f4486886ea5db162c97653678e0219c43be53658c761b8c296534d87ba171a3dbc7b726994d8e2f18692a6c3106c046531b8eb649341ae924f05ca0b9c98d47ef91f21fba9afc7fd259b4b34036524d8eb6190413b8279249920c64798830906b22a441a44dd895a13729aec6570d514d6e335877ca6b3235431353578cb210dc99d47b18f6223fa9aac4830d294bf63a884250ca24bf29a9c17906b14d46139836101860a7a9a7c90d11394d363a8851b0a321874986534b8e9e1e0a9a4c6770f054d1e942886e91631a0495947b78e9a242c48787b70f6223f444f93468f671ecc45853478a36146430b86b90ebd4d16335933ca5cb1d6c16f92e4a68713e426e43598eb60b7c1bf8358a6834b5c40a533f8cf24cf63a7870506fa1dfa99dc6810c854ce621c8435006d4cde3a7875f25ea4cd63a787010ce21dfa2e5c58b0b954cce2c9868507e21c6c2ef53318ca21da63778768a65f096412985b691a3227446885170d86189a996c7b711a2189a995c627057a234c4808816a653189c47e890d11a14c9e2c98597046922963d988a4a5ff1d6c97f53258ca24c8e3a7931f0ebe4c8647e87b7113a242c93c531f884e19dc3a786b50d721df49418516a63b240444f531b887a10ec01b5319886610bc01b53178efa4a0e941889ea62b02b41d68113006d4c4e1b1866305354c46332836125c54c3e9798910a61b1afc3be530b8b2a165c01b53098e061df2983c90510d7238c43553058d261ea647f890111b90cde3d487cf01950c2619b8309027e0e62981d25311b54c0633292b2a5ff0d943bc52fd921e1ec444f890b0f6e23f43af86b90a2d4bee33592f98e9e1dfa97bc5910cbe4aca97ad2d712154bce47b88bea5e309ac15e52ef86c20d5a92ed25d0c4d4bb61ee85ca911f2304471888ea5d703c416752d38f0a4b4c15e52e98c4e228c973c8e311a94b961bf8356a5c7030c15052e185b20d2296fc4a909b51df63a7877ca5bb22744868868a5b709ac16282bca5b3227496bc90d11f94b56471881aa5a7206c4718912a5a3040c09252cf80b208ca966c8d90f7d4b2e1d183f48b9b01642e68234a593011c129820304414b1e1898342a58b016412a8232a5871f6c0b8c8fb0ff105be0b8800f02dd43c608481070dd101860318061012602ca175d01d05d64702876c4e109ca1ba2875d0eb21da100487852c1822614a425f50eb8806103487552bf808a056404652a98ba2105c95452bd8b26174c32152bb80b60ea421683f2a57301641388234a56f0954129829a88ef11dc1d483f2a56b104c22d52b38eb609cc32152b182c2107495652af8022000426283bca553016495450b9849e092c85c52ad80b2095c04652ab8862190a954c237006a0fda953c05b082e023287ed0fd0d1e43d2952c78b1fe1201647d8804a547094c02c8203046d4a8602c825504714a7e0088007000201b41ef87b910c323e4430529d8f6e4a6e47e8766a53309cc150819b06b94a5e3aa865b0dfa1dca94ad2930ece23f43db883911ce0d2431186c8a527184c30c92918d920d24947c8eb11ee20f2946c0810a25235e43686270f66235a945c4a909f2136a944c90d10714a1e939856ca50b243445552838f62243a940c4810846113a653c331072931a66a08c6911fa1edc44e890b194d31a66348d3f1a821d3c66a86ef0ec531a637c8c6899f3162432783bb09a60bbc2d44c699a821d3c331875506ce1de4634889f0f62243c67c527f8eaa198c1b386f90ee549f627c856ca4f716442da52778fd223cc3e952518e3e1ba268bc759086214b267cc67906ea1e0a653c74f24ee345c93c8ca70ac233e438184ad24a149e63a78677084e1df435f8516a4ef1d3c2ab855b19f2329c38186770ef949463be861d0a2d31a63a785351a2e4944634484f922e0e5c3dac7b5109d49d620c873ea4e7494c4554c698a6a14f468b8c69084a145a938c7650c320d22935c74f24e149963a7926b0f6e23f4932883b0f62243c938c7810f061ad43088760a4cb0d2c35d9264a4df243c936c901107549ae3a7883912160d2c3608780a4d30b541a45267890215b2932c34d0c321d82931c74f113a227c3db87b111fa243c3af86110ef94986139835aa4bf189c487925d9202234a92dc75124b312ac28b52578746104c37d83cea4ab211c929c90d121549462558cd4a49f14b4373835ca49b14b425d84bd006d492e21183dd08dd) (ReplayFast.packedGroup 6 0x17ec3458ed51c02225c39e8edd011a14340ab815b1b563b8c7648401007a37040278e7702963b5407286350d5e3abc0fd93e11c46092417793a180da4e8410a53e1850e3a7a9eec5a70ec24eae45b88f712053b8e1fb80351d5f39dc3ab86e10daa1d6c11a8329070e0e2c7574edd9cee052c76a80e5010203c40768d6f1b02024402680cb0f9e23e43fb93ab03dd225e76a86cd0daa4f7c70080e50e863b74206814d0ad6128c43e887910f623cc47c88fb112e1f3c3e385070a0a13549ee83f707463af402083bb098a36ac77192bf035a03b46b78d81012202d29eecec900a6135c6e08155011a03c40768d6f1b02024406553d98d9a1b549cc93970c1a18d43578c61113e38fc9ef85fb0d16119c76a8e0101ca4f843a18edd081a05342b593e307f24f6476480ed00a6023495f81551b564f746e053e39daa3b7420684670dbe1b5426a8505112e23cc43e84a527c64f6427a80ed27cb055404653e3a5963af42248d6f1dc606c474f53e1a7c2143404680ed09c64f629f0c4670eb21d5c1fc93d901da02342888566a75b4eb428253dfa76249643a153dd81f2135c282812b1127224c9edc8f90fc94f5e288808ca7ab4de4451525982ba496271fc6350c9a18fc02a805b08fe38fc39e93d527b24f5a474c90111d21b229ecced51d9211ac6c053d78dbe015c02d86d509ea27d476e84d71d914f5602b8dc09c7f18fc02a863500b611fc02c80570eb21d5c37086d506524f546e08e3f05fe39da71fc0591c7d4f564b9896d264626123dfc7bf00d938b60f78e2d0fd14f4e9e9811f112a1f6e47d87daa7a7102428353d180da02cc9e7d38d0f754f3607c812a913f18d444f86ae82e305c43e353cb86d62ed29e4c7010e122ed29e3c30712224f1647b8826a7871bd49e0c8f7277f23ac36453bd91e6225a9ddc7f7277323e43e753ad912e38b647987fa913f4e5c2fd860d18c24e643ab86d50eb61b3444f87431c5a4eb41a093b5070e3aba9dac36f06e62d3a9d9c7010ce213d41ea8785261e171a9d6c60d0bf61b5436687431c5a17842c4874b0dbe1b5431f86350eb60b3404692a700ae01544d88aaf12b613d423f86710e020dd413582d514b628341a4934d271f4de441f4e2d8eae2b149ca87571a861d6c60f808106824e3c5da838706da38b244fd3970c1a227c9cc8757158a4eb42fd93b3011a14349da53b78e0e136c44785c6a76b1d5c3ac8567158a18fc31a8ee30a7e4ed423f83f70746030c22f53b58eae1d6c60f81e506da3aba9d9c89f0eae4eb49cc93970c1a2b143ad8c1f0e7a17ec63085990eb21b8436a863f010203c42898ee306da14fc757845f27660f3c01a8234913f4eb444f53a590f64e3647d87c6913f1d643ad889f180229c49c6489fa72e1cf42fd860d0bc231842c493990e961b8436a875b113e302469586710e024e94286815719de332c25686f306de1e14489891111c623dc46088eb0b921b2411182d906522e8a9d2ca8b2729227e9cb873d0bf618349cc874b0dc21b5431f86350eb6227c9d893a51c024eae9d58e9ea74b4e5c2fd875b0c6a18fc36a86e10e96318439e889f271a26ac9cc860d276216643ac87570d1614342b384671daa380477180e5274a3a7a9c6d38d273231842cc93970c1a4ed42fd87590eae18fc31a8235006a4edc286808d079e03c422f853f1dc54ede2b383f703ca11fa9dac73d0eae1b8436a875b06de3abc0f18329070d4ece2868513070e04dc19453b182be4966079808c913f015c02a805900b626c4557832908fe19c43808981141a0de42138785121e240444f9259147938b61168e2ca74f180435453998c6a4e4630586a89bbf02fc14f4c619d3e1b543668c610e86377c9c8815f1c014e466ef86cd0daa31843a0860b0c1a4e44700863f0c6a1abc76a939901e6023495380551d9211fc6c0846b1401377e36686d518c21d0430587431cee052c9d38ed501ca4ec42848ddea7634eb428953af87ba28029d6c5751dc54eae76a80e51cee052c36686d50e82182c3a185691bbf3b8c3ac853f0a2610fc0d881af033a13542738d6f1b56377c6e0803b012603ec02780b502564ea63e388fb0fcd4e9e36686d518c21d04305874327221a2c03d85110a1a056c6d5803d0eb21d5c76a80e51dc64e942338566a74b3b543ac863f0a7e067421f81b11bbe35bc22f8093079e02d41d187c71d9223ec200887b09414e8e1d884ca94c3298c530808ca73f1d5c3ad8387273d085e0368217274320143dd539f847238b29c7c059254208d41a0801f255931869cb85fb0c164e44630938f1cbe4e6416682871c4608fc71f92ad06824a829c7c241048e38fc9648e2298c318d463086ae8f7f1efc08f88d90fbd318663081b11dc531869c8939727321cf476e8ed5081a0b0c2fd860b065e4e3c3a5863f0d1635bc01d80e118c20f4c21f8461273e1bbc1e78763074623fc764890100a621241cd814d0ad601b4252939ba7361ef29cfc43f273a06a4700539d881a05342b58507094a225c9cdc8f310f931866b78ed50eae18fc3ad845f1d7a11246308bc118ce0dbc92a9334a7333b5431f80490086117c75e8d6f089227529cbc6350d51201e4798806a7272a7c551808ca7231b7431a86cd0c021aac14385b6a71f1d5c69e875b18220dbc3ac8d130e961b5436693910e8217ec69a86710e02)) (q (ReplayFast.packedGroup 6 0x1d4c1a482d512ad15ce1dd8eb6812f025c0238e21012e012444f8a9b1d76167c772447d847e38ea064d3cf00d9025e0fd8049113e2a6c3b386cb0dd628ec52c8e3f0f9e025c064895708fa170c7ad85728b87010c02380db01aa3ca22b9c07d00de007c11a8aad1cee008403f85730776170c630890b07e9170e08d8119123e00e403687b911f21f9402180470f8e04a479181c91e0515ce03e806f003e08d45568e77123e010c0108047009201fc7928ff301220fd43de8467019511f671f8aad0cea01f4037801f046a012444f8a9b0ece28ec0fd86cb0dd629643e78097019239dc4ab847d023607a448f8043007201247ad8eff07b60b0c15f8815121a22ac2e183bb098a27942f287c701c215cc543853908c91f1e03693cf0171179602180471dd2073479145c3808e01247c881cd22450326556897f12ae3bfc1618f5b0cea0f6c2e185e501920b544d6837f270917960638daa8b8707a402282bf102a243442380b70b86167c81481cd1ef1170e02280491eea073481243db8086011c133826b068e0a82064c95703d22ab433a80c90b863b241ed45c39e1217941dc8049242207347e040c99dfe0b0c064826d057e205440b890d1202211c4698d99016f0bbc1c8409792ae025c2e18f0f016d170e03c801b00de3aba05bc7cf016e03243e780b704da38fc556867500fa01bc00f8235012e012444f8a9b0ece3b544ab8a3b0dd61b2c2c4891f008600e402381fb08fa046c7ad806d0f763bfc47d82c30f8e0afc40c88f711d635841dd84c301723cac78f8d530b861b226b0c047009244c204bc7cf016e012444f8a9b0ece38fc76a8aad12ae1b2c02181fb1e863bfc16186751eb609b406482bf102a205c4868901108e20ec4698d9905de0e4404b8f1701ca03742cf8f64812f255c6cc8a3b02360bbc48f8043007201b43dd88fb0f8e025c1dd84c50b3e02e478d40978086012404b8d611e960d241a3c3611359025e2c480390092025c04980b9068e193c4d6862706c23a026ccc589008a3b7404b8d990b3e16846d386269b33162402280491b3240c42ce8626819303246d547cf9c7e2ab43b389571476012444f8a9b008a011c2f382131ffa44bc26291370e6a0ce488b40b792ae02dc78787ce9e87255c787c2d5135a3af6021804704e61d2a05bc079003601bc05b8eaf9d5e242c0684eaf876a010c0238ee901ba3e121dac043008e3aba05bc76712ae28ec024889f1536247c021803904223af478782ef02323c5c1dd83b5098a167c00c87ad11e61f2405b8f1b9e8a1cd47b44f1780f2010c00d806f00921aa431b86811412034422f8fbf090a2792787c04500923b7406e8fee9d7b010c02480d701aa3c5c2cf8f1a8f9f3af4024889f15361d9c71f8ed514b228ec37586cb03f61f3c7878e3f155a255c51d8049113e2a6c48f803908fa046c08c806d0f721eec47c88fb0f4e1f1c05980430072011c0248f251e3e0ed4115801888fb01e4022801b00de011c7b88c6101a211f43544f0f9eb63c264ab8211123e01ec0218039009201f478782ef0236046403687b90f7623e447d87a70fca1f1c00c80b3076a3d4c7a192c702523c227f9c0470092441489785c522593fbe7f3859f1fdd3d6e1b4837515823c9e33f87908f9f3af4024889f15361d9c71f8ed512ae28ec37581fb0f9e0f6c1b4836d270a26b23e7caad123e010c01c806f0042011c03f87bd0196119c1fa8c61023601b43dd88fb0f8e02cc7958f270b8a3c7a1edcaad123e010c01c806f0042012403f82111e1e046c08c806d0f721eec47c88fb0f9e1e9c3e380cb003202cc23383db076a0fd47ad4f0f923e011401c80491dba02cc3e388fb0f7601b419d8f0f2032167c8104f0f86c20bcc4d6881d0ea609ac486883906913bfe02180470d563b8e31c829c9dbb011402180491dfe167c77c4ed5955a28ec764c0490bca0ee49164ebd9c7e01bc00f807d04693abe06b80d51e1d1ef602280430072011c02487d30f9e23cc47c87bd0f8a01b408d8ef51ff20eec05a4e77808e01242f283b9225d38fe33e86a894b3012444f8a591535388e33e85d894b30bdc4ab807b008e012403e83310686477c88c859f23a51d9e024889f153607ec3b38ac10e1e19fc39f879109ee2962700c369065e0e044d689570ea609ac16a839106923706944884694b31624037801f0042011c024807d00fe15742b18565070a29bc52c8a0907e608cc4bf84ad0cf6175c55683dd045a4edc883859f22cd1d9e3b38dab9412242e34086a8913b227448688ab0ad91e1696e844a8ecf19dc3a7890b12fe1c141be8785121e240441d86a90c721d9c4d6826b25c1242e3a787150e820cbc1ba93491216243442386b305860e4a630c045008e3ff47fd85c51fe5227e2c8889e93b71d3c1338273135a0dec3c282d5121e49b41a448bf917e23dc439489f8df618042da47678086011c3a5c361054107ee0fd874b0086012431f845f113e27923a5c1fb008601249cb85fb0bc231843ab874b0c7e1d6c32686ed08be1d9c44f89db13120dbc99b47678dda19342c489eb14820eec3b393ab0b4935be47188b891a34a74468489f9daa3af42248d6e866f013419b48978ce2171a3ffc8f30f7a01b236ac88103de21143ff44a389461b369cd806c83f74f6436686d527324e5c30686350d5e318444f8e3f27be) (q (ReplayFast.packedGroup 6 0x7ec22287150f7a242e0e88f26908709f432147bd812e3af43de44458e2a025c3a68049113e07ec22288b9153e0dd440d8ebd1341206e33c8049113e09ac16a8349107e210c47188511036245c99a8a950bf6388c2d188eb84460b0c15e48b9870a3c9a40cc6810d5d168e2fd867d0d55111604b84450b460dd432685890de21d3402280430072011c024868b102a42f48988fff1e5a1d840a280dd120a23fc4718901117221242d385e108163bfc1618393067217c446588cd11e622a43e487c10166001c03645a383f6025c75e87150b463c9c3de45a386d2025c2228ebd0b8619342c486f10e9a168c2f093dc8b4719fc3544445812e07ec2d184448c4f12b428c44458e2a3c9c32686f10e9a206431384450bf62ac44d2837511ab19e413588c18ec221d696b9374888b0124222837510e9111679384448ecf1d9c8f54875a442167c909482991c621d240cc7151e4e193437886270f7a20561ba93368f7b26d41b685c28ecf167c8f0462785be09cc97745a3812e1934378874d06d2168c2fd87671d7a189c4d2476786d2025c32686f1266e3af41c285c38c9a1bc43a686271369168e04b85c30b3e3bfc16183690c9a0114378874d0b4640fa313c26b05aa0d242f2d29d1071170e77f82c306d2193402280490de21d3481985a38ec20bbc2d0c9090f6a0e4a222ce3f156102de26293d2812f02dc36b80970bf62ab4024889f153607ec7ad89570cea18ec31e85e10086011c02482a108be27941a3864f0dea16243a9826b05aa0d2441c883f121a238c45a88d50b4a189c22284411ac90ed617486e8816f0ed405b8049113e2a6c04b85e10b1207ec2f289570dea3af44d6875304d60b541a48839121a22d42d3864f13ca0124021804708be119432081a905410f661168331229902de0fd85e5012e17ec55686750bc2012444f8a9b0b12255c05b897f0e1208b42e4937b07b502de024889f1536255c37a81fb0bca025c1da85e10b12010c0238ebd135a1d4c13582d5069220e448688b5016e0a7415186410352118c4f2864f0f7a169205bc1fb0bca26b43a9826b12ae0b541a4883f11c6235440d8839121a211c024889f1536084c37a80970bf62ab433a83b503d217842c4804305861a7405b82bf07220cbc19d83d9102a168452c43d983f617944d6875304d6255c16a83491072243445a8049113e2a6c37a80970bc2162448f8045008600e439887670b4a40bc77c902d0c9e103406a87c6876b255c1ec807d00de025c2fd801f046a2ab403d8047076a25fc1a1822d066244021dac049113e2a6c1ec86f503f6179402383b50b46444c1c790bc8b47010c023829d0b8609cc41c89ad121a0b5440e82f0876b012444f8a9b0dea07ec2f283d900fa01bc04b85fb003e08d4556858900861a2c16185a310520ed46b089db0c32185430b864f13ca117c2188a6f103223ac16882df135a0d244218a3b10a212ac453851690331c5402280470e7a20647fb90bb224e4494262939c90531c5437a86750b12247c02280430072011c48588eb0e7a20a440c91031fee42ec7919127224a089c0a280dd081211243e34829808e012440c91228b47025c38a807d00de17ec00f82350da61ccc3e743d9812e17ec55686750bc2012444f8a9b0b1207ec2f283d912fe1c2411685c91182238c414895707b70b4c198830487b3012444f8a9b07b2168c2d08043008e0f6c4edc76703f6179404b85fb155a19d403e806f003e08d4024889f15361624021869d13b623ac16882df135a1d4c1358349107e238c46a8a598c4e108422f864313ca09f422284411e99276e4ab8715155a162452c879115822ab4380874f0cea276c3218421270a26b413582d525ce0d2252cc9570e2a162440c47678e2a07ec2f2807d00de025c2fd801f046a2ab4024889f1536162402186d30e6628ec4ab832507761d9c4f248eb92ae1c54475832492170b4416f89ad11a71d4c1358349057e212e96a883e90330c2c47547bd877628ea3b3c45f086229bc255881887b307ec2f2807d00de025c2fd801f046a2ab4024889f1536008403f83d90ece1ef435791690d020ab450483f5233e11ac8ce47bd85861ef442586f512ad1ef602487bd12fd212e2f08589008a012438a8957042620544698fe71be6437c70080b705da0c2c560884b0dd21c0447b84a7277d20564ab8715008a012440a902505de471a40ac9570b12010c02488eb05a20b7c4d6875304d60d2441c890d116a169432789e508be10c45378a3b09562052475c6e9094e2062469c715123e1cf4475830b11a61ba2475c0d7008a010c01c8049241640947a9920d028a0244059840d0191234e253895710330dfc40a826b135920561bf8385135a2b043a982d50e024a423f2d28f0d911d9e03e806f012e17ec00f8235155a1b2c369873312ae1d9c3e7c32503c60ca21ecc3d914751ef6116916887b307ec2f280970bf61784024889f15360f64021804707b73b8c35743d992ae01e41618aad0cea01bc021801b0092084c1ed89e507b2117c7c5842d01a11d9e03d804900fa25fc1a1822d0662453a1eccaad123e01e402280430072006c0378021009201fc4f2845f085a28241fa80d11f7a3dd477683d9028a03743e343db8de6162432785a5116a243440a83db057d17961ba8f5b0e1e2b022e1c043008e0a741338273135a) (ReplayFast.packedGroup 6 0x162c2e34219807e086210ac03f04290efe02083be877b01041de43c180820f02059c03b016502d601d80b4817300ec05c412d809e04b2095c04f025504be027812e8253013c0944121807a0482065c04d019508be028822e823f00f408f43e180a60f821f1c05307c50f7e02983de87cb014c1f247818e9e1e022e4c58b0b911f0e48687c28f8324343e0488b921a222a00cc8d90031216e46c885a9013236440447cb91b21f2a3eac8d90fa921fe46c887e90cb236443247ad91e61eb2431c8f31195216647988588fd323cc3f447dd91e61f72428c8f310c520ae428882a90472144411489191662242444c8b3111121b6459886c919b238c9ac43a191c60e82100c8e3040122de47188e0903f23dc40f488591ee221242fc8f7116d2116422885e91532114467489b908a226a440c8451101219e422886690af22a4466481191522042405c8a910151eae47d87aa90a723ec42b47f191f61fc23d3c8f90f4d203647c880c8e1b23d438646c991e21b22401c8ef0d91200647686c88f87239c36443a190a60e82100c80304011f06400820080db1f0c03647bb8f8201b23dcc7bb00d91ebe3dc806c80331ebc00c47ad8f5a00623d5c7ab00313c6e1dd864f0de6114405882a1041e16a278bc74f26910d263a9834886a31d4c1a8434b8ea60d2a1a7c753069d1d963a687648a371d4428d45178ea2145a28cc7510a3114763a8851c8b4f16242d345a98b1216a2537c05b14dd25e632c8978812f1d5c04b4f0f8eae3c9a711c5931c453c2632b88189e0719949a841fb8eaa07ea77fc05b27113bb63ad92609dd31d6c9c245cd84aa1732771c253259d3b762c8932e9dab01149684ec980b64b2a75ec27326253abe33b930888ef016c23b4e8184b24aa211ac059046908de02c82368477016411d43f780b60fda1fdc05b07f50fd602d83f487e7016c1f943f980b60fe23c8c7570f2108e602c823886bf1d6c1af452d8eb214b23bac7550ee908362cb820c875f16541d740d180aa03422efc5930bbd04e602b8138824b011409245b78b2216da2ddc5910b7517762c985dc8bb7164c2ed45d98b2617622ebc5930bad08860238220879b01241e643cb80920f2a1e8c04907a10f3e02483ce87a701241e943578eb60d5a1adc75b06b50d763ad835c8b7316442dc45bd8b2216f23bcc7550ef11dde3aa87768ee71d543b947718eaa1dc2527c74d149d247e023891e913f194c44f4e7780b24c9a700c04924ad1e9e3d380189be715f42894dab8152190a1d5c3f70b2a0eac3744da78dd204546a94d99896e12e401b4d61a1ba47f42b592029aa718f46a940b78292010405b4d538c7602bc9854c61a27e45dc17f9056952b43748e2838f23252a1e33885c894df0ea41fa4a678d9e1b5c39f496b8df616442db874104ba25aa52cc6fb0c021cfa527c7510e9e34824edc7130d02164c2fd9376934b165c31e8221053926862c4858b1a6925fe211848108e525e61668818928f1c043818cfa8e933eec15691648e8f0d044a345b58df649d42da44398e8e1b2c3a440cf8872033c05749778a1e4f5a4b8c15702aa1d0a4b5c73f0e8225960b08342928f0cfc04649298e2a183419f8740923f01d401382209203015c02c832c82631c541a08131064d23fe34093908bcb1d342f248c18b1619d438488c091ab0cbc17848d1a6d223fa460c22d0b9122e63a688c090731bb432687bd8e9a4a6a3b0c6ed0b871934222c74d0ec108ce2c987bc812f1c3c793406fa242408c17791c48043025c024889f03f6008475e85c30dae164c119806f1e4e20ec45c406f80de01f4993859306d20e1c2b185650aba11144bb8a95045a38f2222c06f00fa4c9c2c986ed1c7a1d34468822d134a299c4b28a4e846708cc22245c3812e3af401086d70092227c0fd88391e4e20ec4da836d0b862a7a41dc3751d5920e6010863d008e010c75e8097053a0b0c378874d0092227c02283691b52388417783931092240447f883b0ec2205432689a09037109c92d43d98086011c1504021812e012444f81fb07b2008475e823386ea1d344a389290c9a1bb446a4021907201bc03e801f103608cc3de8049113e22e43878f2706d2158c2b2855d00de01fc01083f700fa007c119874d11a2247c54a89a514ce293c376896585b212b449ec70b2529247e116893d12660f748b548d18e9a25dc4bc897112d6259432686ed0cea109c13588d0917301bc03e801f0466011c0248983153e2ac41c389b506e2162433a8709045a4574881826b0b3e4dbc9c785c89073257c38783831e4d206e38a84459172257a1ecc0970092227c037801f00fa111411987bd07b220e43bd807b00fa0d0c1c386f106ea206c19891ce907301ec03e83431071242e3f7816a90731bc41ba881b06620d848e2481b92ee25e4326933687b301bc03e801f088a08cc3de807b0686025c0fd8ebd1036260c1c38ab106e20f6240dc70f1e4e0da4378874d0ec623f440d890d12f2269441c882784d64dba3b1c74d0ec5206e48188fd11ee24344138839102a2594384822d07b5205613592688f7b17ec3888e22888b025c3a68049113e1c5422287bd1d7a20544d08375103520560f480970c9a1bc43a68043008e0dd440a876111fa23fc4868901107221241cb82c3053a168c133926913491ef60fd8715088a242c024889f153e)))) (q (q (ReplayFast.packedGroup 6 0x219c3eb54a1a92e1ebaa4fc4c501f20482232c6290c6e117a22ec4650c5e117236ac0e50daa127aa4ec2e504ee0d72a4dc65f0b6d52663fd81eea92f4f6c09445cf807603843d744e98b9e13a41fb549590ce1fb2a49c4c5073e0ef2a48c37506da0dc45a8548f8116021434582cea91b0ef442287cca9174fb42895489859e46c2a43c08b010e144a9f6c08727d952163e8938d0165520e167826104c610e2a40c261059d4aa629992a8a8ff105c1fc547d8c5218dc230547b81f650f2a3cc29b28ef069414e547581320cdaa39c1af035a0a82a16c649285951c620287fea8df022c167546d8c9251ae37884448657092401f804f02824b32191c32b0db60c8aa34c14901f2135c096546789c6144aa32c66508c5518e9bc8800a8c30444374545f81f2047aa2ec2070441516e2d78220a8b3047400780b2a8af202c10a54558df616da187c31b061e1ba2a29c5b1079d514607d811e814f029c068544f8fce51363ed811ea897003c05a544981f2047c3ec9447a7b6238a405c80b0fc151161d18f270bee0f3aa1fc091287d0a0e32f8643050616da9fcc11d27f204aaa1fc0cb287e1f42a21c0ff02da04ac3f487f2a88316b41e7543fa71a02d2a1ec093016605b43f787c48eff494c944877ea8772124423926d24a61dfaa1cc6e50dae0ca2a1bc753286650d6466883f12261dfaa19c6bd0d8a50c697c926fa4de0d22a17c25b044150b69828444a7ef4ce49fb542b85a60cc41785429827e505407f87d30fd204aa9b0c04926c1509e966806d0fd6219c096801507bd128e206856b01ca128aa12c42d284714e49315421895a12a4660541f8c224be23f2c7e5102950769d585a4a8371b041a4541981fe04a2a0bc0d901ae431aa0ac09901953e1e07280db1f0d3fe601e8041007e3fe2a09c40d1d9d50463dd88570be5503e25684a91985503613582be9e4f104c793540b83fa0852a04c6f1163d501e3769336a80b0124021845ea8074d2c9398570a80309cc1ad53ffa5ea1d929fec4a9099d4fee08e93f98fb61f9a9fbc6850c854fd640f82f2a7e70b4c9a453f1890231229f7c24b25994e5e3279396a7db020416753eb884a1142449c8930a054fa633183630ee54f9e3818780a74b4e9405a53e38ca21d929f0c6bf0c3a145a183c33105a60c1a9efc27306c20d5a9eec915120e49aa9eccbd709022f129ebc6630ee54f4e16f86e8a42313dc90849a58cf226921f8c6850e360fc42eb53cf8cf24d2a9e6c8a5277f241c9dbc6ef0ec54ece37c8742a73b0b8411a539b8c3211129ccc4ab0a314e5e1dd85a8a71f2bb42408afea713096c1675385884e19ec23a537ba672190a9bbc44525ea1e02906c6fb24194dd63108516a6e7194462d536d814200da9b4c7110bbd4d9616986f126914d6698788c0a6a31c2411688c1269b4dec18253498b161c249e053438bc2176222bc4570c854cbe3788762a64f184c22253138f8623f2977c7ff0fa54b8e1169164a5c312a49a152d78c820a7a969c4ad095632ca968c8230d914b2e12b8238a58f186c3be510186c2440214ac2950c8516f632f85bca5831bbc7df92d91e454abe0c2931aa55310c4931529d830a4a4294dc66306ce1de294cc4a909954a5638184f90f0249cc2b7529384e60d5a948c4310a6614b2947c6ef09f21d8c942c8d10add1b3636684a0a4eb1bb422252718a7a1de2925c4ab24954836388920ca4d30e9c1e552638cca030c2305261888a4bd43be52598dee4f02925c6ef0ebe498c28b890f2495495e22286110ef9493e9298517249718743be52118bc21cfa906c5f7238f175c2ee86291dba471c967520ba5ea11128efc889120d471e10185b6a33b0e8c1f951699f7e12047c2cf85120d0d2e9b8834aa2cf193c27c86f309523fce1dd84cb089621ac44348919122200a29bc5371fe545763418717082a10742eb514f8a761dc28a6d0f521de11ac7c7513784b24b3a898c159068544be98e8516a25b0ef4422806ca1ef43dc87784d72091449e30385b4a24719741e4927aa23323a44875117914a200a7fbc65b1fed441e1dd902ca20b1be47bc510384ca183a880c27306b9437e3af9372a17709841a1503f89b622344505031848a1ffa817cf8b0a353cae3278f2aa05b3d4c7915029921e4c747915025a0d6135c90e475fa63a1ec43af5019877613e425486f309953ffe3d587d09ffb04b47fdd3db0f5d3fde37e927a8eeb14ec3ba4ff38cc21dc27f7d2850add3f9e2d28fc18996222445d4fbf8ca21112298c6610a621dc27ded2d90ec523b624088ec9f2319447b88f8ba5b211127c2c7b30ad93de63308f758a7a1dc27b8c4ad1ed3109428b4f6584c6183a7adc4270a2d3d4e2658f4d910a22827a5c8fd1e8b4d3c92d4f438ca24cda795c3bb0b4921ce439888d09b53ca68b885c5246d3c9e1d183f69e4b229428b4f23884a496a78fc74f276533e601d87c6950f1d649b249a58e9e4b4a486c75b253123ee3a6929491f31d3493848f78dea33e247ac591134923ce2c593b68ebf1d343af46158c2a4a4a2dac5910b6923c6383934c91df1d6c92748ed8ce6492a473c58b150d20563a9881491c7013c9e648978b16225a470c26124b1189e3a7862684df00fc13748d98ea24db2467c66525c5232e20492ae91671384960434d8ea60d322d2c5890b49047601e811c8b8f) (q (ReplayFast.packedGroup 6 0x35942b58d66aae70294985542981ae50a2ab8cdd70ad63752a95c63d2ae1085eab986630d9e0d9c3b987930f3a1e7c31e87790a7a14d4abc82172ab60a82a6dc05700b250e2a05c4811c1712aca6d4acf8956122ca6d458780e20b3a10bc5910b2a0f44abc863d07b21b8c372819b017606b41449101042e55f4567930b0b0e0452567c5910b2a0f4449d894b12a62514a9589308b0f36440a28057261603dc08e87df101255fc2c3847d1c52502c70545878b0e16442c98737159e555456c8b2916622cac5848b1d0ea60de416c93350e0a1bcc2559118959f16442ca83d1159a2b245678ac72a562b2aabfc05702664c2aabec6e50c7a0f6437185930b2e016495b82372616553e0998114842f0a2431e83d90dc61b942c985972aae098439c821700b208dc18b954eaaaf555c73142178512085aabcc63d07b21b5c37186e50b22165c367829f0536066c05d81ad2a7654b4110891f0e8a022c043930b0a26139c08a5573aae6198c1b386cf2af21de2abdd2530f0155e631e81a72ae155de3478df6aaeb36140a48df8aae70d9c6f555718542556c14f556f81ce37daab6c44901c202e2ab5c13d2ad303e409455678dae1b9419689010266354aab2c7c903d61ffaab1c8b71145554e2cf8e0aaa9f04549855547aa9e3ae42038ece88fb554c23e8e1e842f551c74b8e0b1b2239fc7148e892aa6553c0a2859f00a207f40728216aac305340a28da0aabf0374aaec0930165556e2c88597285d556607380d91af5555e6c882ef1c155556744856b1d19554e12582451c055546020803f1c21553e207840b1d6555360fe93a0aa9703740728d64a8b31ffc3dc87c90fb65162aa4c45907a1551e01e80411b2d551607682ceaa873b3c2b58ed89caf02840684e259c4a395c1208e3a9c4b093c1228e24aa371054a8d55419b4215ac6cf553f81f602da72acecd0d1e39526bfc0791afd54f606e8093016605c60b881eeaa7716442cb9508aa7339b473484491ab154de2cf8df0aa6b04fc095553390b61faa6dbc053009e36daa98cdfb2a5f3b342b58ed6aa5b16442cb825f04413f9e32783bb1fcd54ae24a83bb1d6554a675d84c51db5549e6f884c51bf154962568518aa470b3435755218b2216541e7551f8b22164c8818f652a01547642b87baaa37164c2ca84e307ed54669368348aa2f3b6c769856b1bfd54562f18ee49ce7387c6d282ef1ce5544e2c8859319a633742f18cd8aa2316442c9807700ea183aa87ce070b3e39a2a86cdfb1ce20e3c72a550b82c20234130825d0539542612e8220aa0f1bd42cf82f0aa07379c6f082ef1b0954066ff8e75071e396aa7fc255046953d613283429b0316442c98089010e183a6bfc08301e603bc47a494986ce1bf637e87789273060c0bf803691270d0c17b8893025913ce02784f31efd174e32f927a89e701447ce85d3062e3eac27980531f8a3b547bd89391f9a380437d87311f864b244a48fd092733b547bd80511f3a174c18b8fab09e624e42628d7f1f8524e60288f9d12720bbc7ca86fb259135fe27980531c023f122e9c0531f8a13c42e94a2787460f3a2e9c4f300a23e740298fc51d023f446bf8fcd144e022404581390062040c2e98236944f35fc7e680531f8a01447ce8e811fa2289ca818138944f13cc0298fc5006600c408183f70ba73dec0298fc500a23e742e986cb1c021beca7a8fc31f2a13142cf8a269aff014c7e280511f3a3a047e884f302ae04e40818e010e6a1bec7bd8fc31f564b244a4cf9505de167c4a444f380a23e740298fc51b0235fc279815709d61054a7f8139006652942ea83f6a9ff015c190831d062e1d042e883aa89e753fc7c780511f3a014c7e2950129f601447ce80531f8a36046bf9507006600c4086823709e6022c1fb550782a601447ce80531f8a36046bf813909e607241058fbb046e095412b8fa707123eaaa80c0512a023e72a7fc0531f8a36046bf950709e653fc0298fc500a253ec7ce44f389de13cc374550780a23e74a8380531f8a0c7410594fb046d541e12a82572a0b3e9c1c78faaa9ff01447ce80531f8a540474094ff2a07055421c550186420c5c3a154ff82723a04018843929fb095c11b54fb8ba2175439f4ed582a23b52a7cc2b7227d53de12a82630bb953d611092c904be176289bc5df226e175aa79c665054153c6078845ea9df1c9439786e8a9db12b428e54eb8e0a4be2a74c03104414fa637c93e8a9cf19f42fd86a8a9cb1f543fa54e38e2a0c9aa70c51d114a245475746b3895a537a358c6b30c521ac2478c58b11e114a6373851f0a5249341af54df888a537696c8f5aa9b722747ad54d985a61c2c3e154d780624b3a870c6f90f2614c2867d0c721c20e24867531b8a524c6aa6ac71527a5534e211846e90df21bc22253d38eb64f4aa68c2350649533e97c861f0691533616f83569c7f17d471f54cb919a2002968d42b05a64b42a64cd6f114522ee43688baa98f106c1e954378cd60dbca1b54c58bee1d12a61c3dd1d5e244c414846ea9833d6ca5fc8a5120e1d92479c3dd11e552f66e08392a97721b447254b984064b3aa5bc43108760f32a5ac6d90e8952ce981877ca96305e488054af870a04e2a56c60d00420232a55c10d021e1c9e39887270dd152a61778214a94f04e4a52c10f021a1ba2a51c015001e11ac06583df0faf) (ReplayFast.packedGroup 6 0x56ac0468f3501a603ac2e78fa1277211ac04880caabeb10648c39601007a0c64a3887c9231e069c0c88f352122024cad64df3882a057c2718df2abe7057c012801d2be6462420a84eb011a07e428955f3821642443f091912316057caea9005007a0c64012801d006657cc8c384192b56023479a80d3012651c43e480b5087e0f2aaf9c05302164244207803d063257dc79a95df8126038406495acabab401409e8149028e415c8c691772b8f39147248d998e52577a41ac46b03c23e823f0d005004a1f8441a81450292430c6cc918caa67054c0ae8c609127135cac29188906b1f848028033106a224c8c69495898a461c8c7841b2b7d224e0128892906b1f840128835231a224e6cc95c6906b03dc802811f0fc6226c41a8507081a462a41ac835200a0c6407b88930fc2463c0f681a721851f8680295fd1e6a57d48028f350fc254cc21f883501ee0c643df83fd00665254aea5533906a03dc08f87df0f96391472480b50126424408981112a6657ae393918caa6703dc18c8893ab62462a3f0c835200a0c6401987e1231a0524262918708360f2c21f918b01c2103467c4835809e57ec82b47e19126442c8028e451c921f84a5590568fc3107418c80f70062049c09e873d22ee0bbc08e87df0fc220d419e82f72be6318418d832b231210048c54d99883a1cca151c4c52bae11648c34299853218c41514893a00a224c82b8d990066391472494532a66461a6ccd0051126415cafe95fb2bd6430c6cc831901ee57e2b00c0e12bff57dc79a55fd8292051c8c6873d22ed57ee018803300a60144afe9189227e04d420b85d107ed57ae01995eb2bf6462aafec05300a2462418d913eabf74014aee95fb23195776072814501ee1314aee55fb912657c682b8e451c9252aaa99c4c5295646326cccd99292a461a449cd99230e224ca4ac4072315224e44991891b32461c20b9005027a013c01e8319004a5254af8808101a61ebc3ff93db0f921cf4a9990c32b5603ac79a918b2b5e3e82af8c13d009e00f418c801d254e57ec3f595f1259957ee0af90c302c254ce07b81272a6a04a426a82f71d023182a4ac893231236648c39005027a013c093831901ee00748c684c5292a54cc95381632bf31efcae295f7834e463aae2d5f51e6954ce262813d009e0c6407b80d30f7d525609e804f063203dc3df801d01a64a9c0ae953291274014019949511264634ae295eaabeb03848c555c5827a03dc018839f098a08842cc83c110aa4f6cacf4893a92a224c17b812700621cf4ae255f385ee049c012801d0062034c04681612b8b4b3c630549587fe36648c34893a00a04f401e8893231a107439e9495231e15d4289815f2b8957c60af9533a18603948c55495883a013c18c80f7004a007426a812d0fd64b34069850d0119516ea4a83e29b3300cca294893806200ccaf58d990b32088218cc31922ee090c89f823d0062224c11a544da4ee04a26ccc4c5073e51a4a9983c091270c648bb8249221609448c88031047a17dc110473382be56aa2d6c503289a225218cc3190e72464a18dc5d1046d0c6618c823d0062464412295e2863300ac012801d006200cc7228e4905c6516c885823f049644fc8c8831906361744af48d990e661ba218dd45b221608fc89f83190496464417182f70636415c0358067047a03dc7228e4923120d04399873d21e2463480284d7112651a426287e7230e4e3403180331c8a392420d83cf079616b421f86e9022642448c795ef88b255a479a55ed88360f3aa2dc71528b557aea299186abd3105c1fb545b9c923914171945b0dd200c411e86fb0441516e17b81132122516caf0d5e1231957962e98220abc31cec8c9545b80ce0c6c82b80f702524f6c3fb87e7271a018c8c7945b218607bc2b5918aa8b701840d38f34863708f47228e492bca57848bb8317063644fc122823f2322516c88555e1abca391472482430492094489f910b23220c84af055e5847a57948bb95e782aa0d0aaf2c23d0062090caf1d2cf227d57862d794a4abbf1cd4a5255dd8ad64b0aa2dc03128b65292aedc237227d576604880b2abaf1314aeac3cb230d574e1d184130795574620c8512ab9f068c8c755ad81c256b2ab4c093016938b609f8e2d0255513e09e944f2ad1573620c808cab97024406a80caab93180432986aa812f1e6404b55c78e7a571639b8a94862b10541f9430b862a0c2c374547180a651c2ae1c01d004a0232ae0c3a50799172e47488bd0b9556fe22c83caab7b1c4c38883f6ab770e8c79383f32b731a142ec55b7828a5142adac5b10799514e20d9452ab6711ac06547bf807a1efaad8c03d029210343df55af812256b622480b4aa471964a9155ab808603bc04653a5880e036c2248091274a1282ad4c7f50f9602d2ad3c36d102956961c292ceab471c141b9833124aa4be2ad0c3a707a1567e26b812aab3b03ec177811cab3700d41f682348b5f16bc964559980a210142e287bb102208baacbc03500620f3c0448124ab2b00d41105593807e050c027841127dd564609f80ff1c5a04a2ac7c3f907f6021401780d0ab1b11ec1f9528d810a4a32ac5c23f03fa0862ac4c26504ba16daa24c13d2891561e43292cd000a0f7a961c1ef2586047aac2c41308f64672ac1c235005a0342ac0c38b1cf555fe95b8234aafb39141c78e62aaf3))) (q (ReplayFast.packedGroup 6 0x4f40a08143200a45dc3f0918c822304448c6831b0e46464a18dc47922ee0014088918d024e0c6407b8e451c920c6c12c825f0e62318488590f1200a0bbc416c33d292e20b2449d51d0bdd0c6e23c831b09aa0014045808702224634449831b08f21354002808b010e04448c6872d0a2615f454a48938e8215ec289447982225782089c11328c1044618d84d5000a022c01984d723120fcc23c83f70222095c13295bd0bb117560488892822345dc18d84d7231200cc002808b09aa462c2068319009e0c04a239091020a401401e92cd0fd61f7c088811307ee049c07b8e451c9204a463082530baa442c37482ef293e38048c354478636135c8c48033000a022c26a83f323161034ac68fa108ce0c040278127063203dca0a87d30fd21ffc094803f221609741298c609127035405a431ba3160c6c09e8141028640148bb918d1c9239143f048518cba16da18dc851200a0c6cae790c290a300f40278005063200cc428880911260be49669187081e464412c825f04ca44fc885917703fa0bbc10c85992bd9224e0708f35063657dc861431b809e0c64019813f063642440898111020a401401e918b01ca13a4a2348518fd6238a2dfd18d0e4e464218dd18b009e04fc07b95350fd61f9c9c6800501160c6401980e5231e0be48c395bf1e6a57141e542f98082101c9664005800a462a077c46707e500762339414800b16fc86180ef0206415c08290910212041c18c80f7006603942748e471e6a56ac0209187000a03a400e918d0ad638b426a8892803b009400e815b2b990016ad580050636464401980ef020e042427485bf218603940819057027e041484880f700623e84ae19189288211ac3e988510fd20f8417c8128ab8756ac02091870066104c1e595ab0082461c18c80ef020a424408190570b7e430c0198107021213a47238f3508b2463aad5c03301de041c08484e90b7e430c072810320ae04fc0829091009e0c6407b87af259a4ee49ed87fd02561354ad591892b863e84a0a846707e61054ad9918cab8703bc08190570b7e430c09f804f0066041c08484e901ca0c643d795ab231204148488e471e6a009400e80e92b8646340ad95d5882a0232ae1c31901de040c82b85bf218600cc083810909d204fc02780e5259a1ff4ad9c56b03dd56ae077810320ae03dc2df90c3027e041484893db02520bdc9dc80e5006251047d081e5230a0c0caf15441813256ca18dc03301de041c08484e90b7e430c072810320ae04fc027831901ee391472494410f5e4f6c18d91892b3e57aaa20c033008200fc8c3945322150c6e20b80f7063203bc08290910206415c2df90c30066041c08484e91c8e3cd4072813f004a00c49dc93db025204ac17b84d506360fcc6308467257e50540748fa089d30ff42078401232213a48c44e478076039409f804f11331ee4448d38d2abd13a67228e49080e10348c3918d288213a437447e18e521cd487845bfab9e03ba17cc2f70b7d03be8c582f91132054c448918d200a391c262918701de014c02691891f42104c07595c281df401417c810b21222264448918d1c8e0c043f091910822575401e831900661ee49c695ab010a03bcaeb8f352b8b10fcab455aba00a0be40859091113222448c68e47098a461c8c795d50fc246442088319060200f43d793b902a6009400e808d034e104c79a9189012656cca99c1c71f41391e17c889902a60c043f091911122463420895d5200a0c6407b8025003a1efc08f8053009a001c3ef91891f421f2c075808d0826461cad695fe91330c0417c87e1232222448c695d5200a430c8c588992bba461a44cc56b01ee4b0c2b5803d06322264209918928e2526244cd18f0ad6042c84880332bae0a8c21f8f35012605c60b880b4898f13148c3918f08260a8cae242f98fc24644448918d08225754802831901ee415c02782f9230e13143df8301a316039406d90c3039e3e8217cd0570fc24644448918d08225754802830105f2430c2088301009e00f418c918b01ca15ac260d2cd11321412180c04f007a0c6407b803309aa135c8c4841307e656ac23387ff0f7e462c43e84f92bae10fc24f42f9abfe54cc8c4841320ae013c3f091911122463420895d5200a00f418c80f700660be48bb815d2b86034c07587b90f7e3e849c6960085f346242098411007a0c6407b80331c8e390c2d684c709820f3c2cc918b009e03842e787bb27b6215c09685ef0be60be417f83010cd2172aa99d057009e1f848c88891231a1044aea9005063254cca3493db231e069c79a85cf2315576e433806caa6700c417b92cf2a65511ea2387aeaa670bdc6309533068516fe2df85c52bb55806aeb80912be710fc05a55abab1a462c06d8fa091231f848c8918b081e56ac86180e52be6462420a84f72baa401401e83190066138c1f984671122415c085909108f63e8402695fda5de5052448c0e5007a0c6407b8e471c86013c3d792cd0f7e4f6c3ef811d0dee04ac09484a90e16136c1698890abf74b343fe81eeabe7462c7228e492be6415cafcd1932beb1cb439194a4abe7014c3f09191080a401401e95d5063256ac86180e50f5e4f6c07b812905ee014c18c87e123221014aea9005007a4b343ef80f7023a0cc44b29176ab5757543f09191200a0c64012801d02be462c20795f320ae013c6f991892bea) (q (ReplayFast.packedGroup 6 0x482aa30c8fd0c3e518295bc2730cb24adaae4c41707e54d8e1629362ab8f19d42f185aca9e714bc95748b18cb210dc458542f8cca53cca17829eab8b4fb4167812503f206f2817c425205d570e32786471875482e90592f8ab7f51ac9b88814ab770b7c88045cb8b16172aa56c60b29594fde2c993f69e3f162c78f525f8e9e497a2dac6490b69461e2019186905b05044165599848a56622c3c0750b0d4b0e0a292c28507164414144a3829a128a1d5c05b075542462089090a5331bbc94c45ad8c9216b2716c0ff1c5956d609f81eea947036ca5154c38cee530a98dc51f263550ce30d9432a05b12ac81651078de6441a47ac62b11e9563632a958cab3b051cace544181b65102ad7c0df016956ae20995baab3f050cacf558781b656baac1c13f2a7954ce0769582aa57051408f543f81aa50faa49c403292552a612494a8a88b106ca2242018b1e08023e0c58f0f810e862c683a088c7197423150c384be430a6bfc41b2b6925263158d7e8cb7196c4a454eb8c5654aaa0bc159024923c633988f09c7f194c71f538781b6505a7c3c0e71f0d239e38088e691c704f447148978e02225a459c3a7116514de3cf8536814f03b405344f3809a13ca513c413144d395e0748e56a7071064a90519d882646720fdc62d03f53b8e1018ee29d93104c764525f8b16497c99a52e5858a4642658c2c50b4251b250fd319270605f41ae45b5a41653aa0c1c64503063324323864b0c92331461a8ccb08c714f44a4418388c62f841b082730c2219145118a1f289e332c3268651198a30d458481831e06333416195a325ca2dea231c6451446287c58482d519620d9c665864d198a54cc0c1c7990b6905fe061859108622a1c231864302fe060c1e39386a3230db4a5e95a699632c24ac38ccd0f3219146588b092b0e3334ac68ccb0c9a33145118a1f0b6b19fc38786010df657242da874112d60b343a34cb1ab56332c3288c350a6632e458482d50de2185c3b1919111fa33349a785630a2e12b465855ab96120b5429e8c350c9e331494b87952a6556361b387950eed561e16a9190aa674644666549f86ce1ddaa4bd37d12121d8aa4ac1f303e20232a30d2890691517e1b3879d252d46461b786110c8a18641a49447107e1c0496a8cc70466088c15e91910586332c3ce85a2a8af574c2eb544f8f3a4fa2a26d381069d511e30886192861509e38e85dea32319e41ba826b0efe23f48c8938b8d6a1d8a8c8c3750cf24be4487926d2b4e2c228c7c261271520964748825060921461e58851079d462638d85dca30f014c26b94272b0e000c3f5812ca2ef022c04492cf006204e289fc04f02861ffa6d5c0ed01a2029c6d5510b8e22175a861c5b104414246128814f0ffd415e32c86aca00b010442c87ff001a0ef279ac029079d02b63148639053502ae05680ab0c853b7621f95d29c933b7411a4e458d0210b432b86429b331944212844a98c344049598b15830220d60be930a8dfb108c22545bf8f521a522d6c2c50d2514de37c8536898f1b4436c874288f3505407f944c87cb19bc15f431b8cb61bf218cc91726950c069858e0107461ba41728036854719f42eb4111838a14b2086c67d0d5903be07c944e802f04f4a2f40059c8a39240889057000a57e48c64005802e135418d811120ae040c802803d02164244002808b063200cc08683012bae13e48c5843f231e0a8c79a80e12ad21f243e687ff1102014c24f80ef23110c0618d811120ae040c802831901ee0f948c4805306021efa1f2c31b0222415c0819005063203dc1f284791f4201343df447980660014045801709aa56321f2c11120ae0c068c580e501b654cc86140178636044482b8103200a00f4002831901ee043423c919104b2097c132913f221645dc02882ef002e04843ef83012599005e00284792322096489f8051002e46241f2918d021a0c6c08890570206401401e810b2122022c18c8033098e5254aeb87b91e6a10fc274d38d2ad111e600b9189021a0c6c08890570206401401e810b21220014045831901ee00cc23c918d0b7e461c2748253227e01442d684c72bae1ee421f918f271a57ba274c5bf230e11e48c680172312043418d811120ae040c802803d02164244002808b063200cc88584e9098e575c21f918f08b23cd4ab487c90fba1ffcace805122ee095c89f44e988f24634086831b0222415c08184e9200916fe088905708f246340819005098a043418d84e981ee16b223cc5e1002e4624088905702064014002808b0066391472495c709d645dc1f983f72b7a1a14a5285d91c021bec12991872216167c1778b14821b044482b810d021e00cc274918a87cb0444af840178222415c086810f1c8a392400b8403080a16fa00bc11120ae040c802831b000a0f9489f82532216095c8bb810b2122567423c811120ae040c80287d910c200141f2913f04ae45dc129910b05de0f7c00b8d9887cb0f947d0811103c2415a1f2c11120ae0f9423cc83523150f96088905700a60c6c0819005007a0c641f2801708f20f7a1f2c11120ae040c802800518c20f942e2919104be0994885917705de366618d811120ae040c802831901ee515c08e4c618222415c029831b0206401401e831908f321843d780db23150c6e0889057020640147228e490292051c8c68d9922ed04467228e490222) (ReplayFast.packedGroup 6 0x5ab60c2924cad570e1438c8790ad531c641c28f0ead4f5a2447456a58bea1ab2b51c4a912795a86216845ead3f10b4931569d8ca231627f7cfef1035596607c813d2cb13fee7fd812aad371a0c2eb5617858a585ab4cc41907a5235e46b86fcad270b14b495697907a4dbab49c66f0d295a461c18ee8acdf17841f854bb889e52ec34a51078956441a10dc7a304354d7e4818835910a132a09ac13509720452411c763104624220c3c6d705be0dfcafc8187120220d2653c1ef00a24d7a10dc21b0f36124c6538c1d167e599e377960f8ec6571647e92892b4d24f63a6836b05b224f2988d2892d11350616c86ef2ccd329e653879b04362aec55e965e994f086c249879b0dde2cfc3b188fd2512350424986ef0f36086c59f87631206329c638931105be14e413983611e064404467825b02fa5712988c81f176650ac10782732621329e249879b04361bbc328844511fa4a2459f8ca71a83569c60e4ca78926086c3cd8d1f0dde194422288fd269e587c0b28ca706d23bb2653c49304361e6c59f8d1f0dde194422288fd269e587c0b285692b761bbc328844511fa4d3cb0f89090f6a240c40f890510d61094255874d1766329c169833128564d241c982f3041e3504071811b2c1e07bc69d87f907764e34aaf84508437151cb37836d043559beb4984930dde192410d844511fa4a243cd96910c4a10841a482d52cdd5a4624986ef2d22086ab49c49304361e6c1b69692ad2b1a142eb56938dde192422288fd25125a4c312842506920b5459356938dde5a46324844511fa241413592892d1219243a6866f11995a3e0a6953cad1b1bbc3a6968b895258f2b44c6230d8a0d22b33c4a92ccd5a1ea158393041e0b0c14e421b8a8e086ab42c12704460cb210dc21b0f36300c24986ef0c92111447e934f04361e6c40d96838a9e2f6a10dd4f304355a068cc917eacff167c1df567d881e57eab3dc37116c959e61b88b9aa9e70da4774421b8f36086c24985770c9253cc2a38c02a9e71bbc22288fd269e3c8c92d8bc90842498aa5ac6d1296951d620787fe843753cc2bf85770f36086c1398361030a23bca4e81b9220210c421e843b00860b9c4f78036843753cc2bf85770f3609cc1b0947514f229d462b92631e06030cb1388cf143e06e4082821b2b8951d6249856928e953cea79967584e657faa79c4930dde192422288fd269e3c8c2bf857709261e6c1b09675030a44040db82e7008a049403994f2aceb1bbc324844512121ed4b3a5677831257e2b3acb9b058a0e4c1988b26ace7083ca1554758dde1924222890525aa23f49a782c50cde22dc2d686952732103c40d925b0c4a0afc43cc0db093e51d443c567180a20134160566fa8462bc2b36c6d30db61d12b35c423119959a633d88ccac4750540a59622accf1c2c47d566586620bcab31c05900b6177ab30c6410539593e212844ea333593c8cc565f86c253cab2ec203046916e632f85b8a777032c9dd81eeacb71fdc0f74171812603740b850e387120e3c8715659a7f604a2b2bc0fb0239595601e804109a121f643e8859077d124e3d18492ac47103c97744938f361e7cb2a84932c46595ab28c263059d588eb2c96230f3659443cf8b412caa124c55f8ac30ad2509465784270cda0db497295a706720cec41f928925aa20a445b8847281a0e5c06b81ef0ff61ffc2448697080a11bab2cc79b058a5952b2bcd210862508ab1ec58b2c7959563cf8d4489271e7cb11879b2ca22d042498c72876b00cc01a83b49043222441044938c962afc561856906da0b1433792e52b4e0ce419d883f25124b5445b8847281a1a541cb80db092657eab29c4830df91a361dd86f30b1210943258d6f10d62334795868d089559463cf8c1eac9f0e2c864434d86da09ac1a6564da6f223c2b25c8bb27d5200e2658889100559262c586731199591e25a86e8ac8b0b8c01b56438e3a1772b20c3cf08b958fe1d8845aa89b5134b0f563d8e0e4f029a1d2d5116e0af43498223268558ee29c94bd818651f2974c26b058a52f41a44351895619bc13587530c96587c97486bd0d8a0d42b1cc6830e2e1762b1bc267119958d6082812486a31d4c45088a727824df43118350ac6710641e552e9884a4ba2b18c04700860a62b17c64b0c8e3192955c657255558b61b88396ac57108c22852e9a5d2587ab11c79b2c454f7e16f93deac53088c1ed56278a72030c0de53558cda4d52b11c5772c4558962c58709045a2092b11c1792c45587e255961eac470d843cf827306ba0b9c16f8b41176a0cc4b1194172385588e0fa81b6ac4335bc4358f1aac3f109428e55c5a5d65712b0ec6290c6e116ab0dc3a507a1586620c83ceac2f19bc34956158bee584e38885d8ac230e941e5560f8df617dc90685b78b6e16ec20983a30cba0f2a449c40f112558360ad812487df016c1f78036ac17095c11a56098bc6350ab03c4ab0a39581689b8637075d0eb61d684beac0704cc01b560182f20d6aaffc1792bf30b7c1bf835ea25f4c24256912f121d57de99688da9c47196435748eb8cfa1ab44758e22abe3088c15e55ef8e0a494c94492f90c3e4dba2d3c64d0dda169a2d6c66f0b5957ae118820ca8cb10c40619464abc710c498055e18cb25776139829aabaf09ac3b0937126dd573e3cd870f0f21573622288fd25120dbc382936f0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x194c9d347a98cb2377a29bc7a92d2514c66068531180a2b6c29b8bc295b72b6c5fe84250a6230145a58bf10aa2153c60c8bd5182b19dc8974adb8a62151c602453196962fc42988adb17aa15942ad8c1917fa2f8e2128679225d2b6e2988b4b17e22f8c5fe8f71269e22ac56d4be38a622d2c5f8855d18323abc48a87b315b72f8c330c48124f914c65e18661269e14c460a8b4b17e2494cb788c19181a43845fe8be30aca2b6a298c66124a64d3c6068bc316962fc45f186f90f3a14c45fe881b11b22f5430e93090aca306256dc81b17a919863308bc28203040416b842908565db2330cb4b17e22f8c27c84a91156220c606866115b6132c1d8853d182e2ff42b6845b084210b446c8bd5114a122c48a8c151d5e563460c4c17981a14f4330843108b52b6e37b8ada981b2d2c5f88c172ef630146068c190e062f8c25486ef249613e45fe9721110623f42658fbf076251945e15721981a5c8460c4c0d982e1c3cbc08c150f325aa4bbe86450c9a3034bc2c60112d55e06324977d96962fc42b2855d17aa2ff4256977d29bd5deebbd855118315dee5a58bf10e062f8c2a3924b17f95c869298b4b17e23dd638196cc96972d2c2a68c0496975dec5a584f717c65e04bc28c170df2206ca05934f178622ac3309721182a1e747ba4b4b97c65e042b18c19169612d45fe881b114a5dd648a83751e2d2d2e5f197812f0a305c389856318321be4bba855717fa109c40d97891146229441489150efa1c145a5813709ea0f54237848b2f0d5e265f197812f0a305c389856318325dd4213881b1146229441489150efa1c145a5813709ea0f5423784810a7a2f0abc3cc150caa1e743b85785af02158c60c978511fa4d3c92992792ef55e169db8be2af070b4c37b88e8af0315845ea577fa6961d7c487577d8dde2f8abbdc55717f95de61988cb0aeef1ae422257758cf2158c60c554d847e5532bb9c7e102495dc620c804900aa03b48c7576fa36e403c26291a4a39f0e348e741218fbe0482b25cf2b0776592a88bc7511ee212b488b56adae8e14d4b56576d80321fd40b5576b8d024d72bb4c4ad1eb55d9e2d393ab0ec15d9645b883eaec703e43df5761884a233249ec4ad12795b161b396c4aebf102cb3f52ab8eb24aaaa51c40129455a9632996a4ae3f1c0cb8f53978de64e5abaec6572d41061e31e81869e571bcc795562f8c9258baaf5c2e12bd5081e1039508ae8f14d41b2818506ba1b4cba388eeaeb70144a50430180b60c02bacc1450f7d5d5e327974cadfb0b64b7e8826a5cf09ac9738826aeab198ca4f575389564dd422286130c2e4f04450925aad371c5cb4d575188c21174a3e842f2bda4d722dbcee30b6d5d3e25584a919d15d361dd86fcae972414ba4c86b0df9235e21188d68dfb120437e57478c5e1de2ba2c8b72e7d5d0e456856cae834dc4413573f8cda122c348573d8cd21a42a21c09928855cee1d885e11fed5ce69a7881aa7f304f407c93f8ae6f09ac1a453558c964d52b58c17b2d610d2e1a587628eef14ec3bb573584e24b3a1e6c3a307995cce340847eae631b0c7b4572f89161a52b96c4950c961a52b95c66b0d21534e24094d2ad4b19f4b52537b8d024deab94c86707c159ae328966aae135c2441e5727a4a63c5a614c48b092a30a2b92c49515c140a681492f8ae4750ccb8f5721891615b20b8c44902e15c7e33b92f8ad7b0b641bc96bc84f709ec1458642ae3b0414b0645db8cfa176ab8dc58b28c62302b8cd3791181200e2c483bb10055c5e1ea846eae2b02f421984608cbb197498c9715006d05460a88138ae2b0f1c22d5713a88e482ab88c4ab283d5c3e13585e4ae1b09ac32685e4ae0b0094b82570b8cb21aaa2f2c5e50691507ea0f86130c36482ab84c81f05e15ac629996b0ae0f1924222570580e60492b81c261257d49c63309270a6271624989876087d70fac1d757018cd619dc64e56ff80ae01540f353f5a7ea240a8e3d27b2ba6471ab7ec22d107a4f1418256fb895612a46705375920623f49e0934f26e95be67df92f51d5d4e6e93687b127360d222dac66b0b695bde13596eaadeb4e3405c560186ca5802b79c2590471507e3a688e92782243c481941e8c4f189c9419308ade319ac98456c38ea21df448896c3121d5a5638e9694a8630dec33c826b28615bbe9e096ed9142145ab75c67b08464cb2b34c4272cd15ba631c829eadcf194c93d56e58cb20a72b71c903110a133aa0fd41f08895b861bd8780a8cb14cca3256df85aa4c4ca3552d9a5b24e62b6ec64711995b6e1e8841eaa670954a9956d998ba327c2418d2ead9f5b3c57456d785be5b560c29100ac8b0b84b2256d381ae07ba41ac83512215b46320843b087a0f6401b56cf965a120c57c47958caa1e543b856cd86ea1e0292fc67124bd58de8148780a8af19f4a2b532b8b1619d4116932a9e3721ac6b785890c9e58dc78d5317a62e3c8aa2bc5f528ae49eab65c8a51e455b2681e9247098a48aab63d28310355b16330853d0ef21b4ca5856c3a7825b0698e9374ad7f1a0435646c98e9e1b22b5ed4472b995a9e1b29352a99f1d4c93696a6a8674a0c7ad46c9a8661b249e0937d1222533aa19c62328655aee1b6837518155ae6a4b8814ad6f480c8f884c520455ad620d9520ad670a84101957ead63030c0dc56af81ae5642a37c08528dd) (q (ReplayFast.packedGroup 6 0x553c36b86330c7618ac36782631eca551420b841b083a11fc3a182170f4a15dc22d821b187e31fc2418eccafdf1a3c72d57e38dae1b3c10b87410e8a15ec3d257a18dae1b942c98597046a5e82abed57d1bd5395672a8edeaaef37f4abb8de4aa9f2aecaa78c1d157a18cc31d86e50c563182aa7c6d70dca1b3caa797ef2fe2547ebf18743064a0ca420e81c92a3d5fbe10b97eeafe31b5c3678740afdf1e94bf4c21b19b9553ebf4954eafdb38742cf8eb6afd718ec2c8862b0b2a11841e848999be2357c6e880dd028a2262bf4cb3f065e5f9e1619190aa9f5f94a9d8abd15761b8c31e86e50c56165c2ca829d033202ec0d5954f006d5f9631e862b2a760a6aab9c10b2ae55f8e36b85910b261b3c12c97e18e865f7e20e860eafbb086ca894e4b9cca392c1c78decafb7086c3d257d985de447abebc64926455f5687d97d3a48e15ac92157d1a372487c1c690faae8b0b148dc56bd8cbe17dca2a545fa7ea1112928d64524a14626305860d01192d2e9b38530934701dc039851291771a0402d80550f2b10b423f45db8bb62644be8807300ee158428945db8f2a26c42ed86ef132921f621194c28f2b1e54be8899f00e601dc27b8513132a21f42b688ad263a206c2ab899c90fb122ca2f89a88bb713dcbe8899f22d21e542cc807300b6016403b876311fa241c92987b30ade15b4072848b135218042ed8513132a14c443e9367133a15544dc479593461e544d88b4b00b208cc29891890f321bb4be8899f09ee45a44c697b10bc222ec45e88f1133215544ce97af1329462632689b926ce243c3d8876913292d2e4d18795136219343a685892fa2267c02d805900aa26a4336848b169626e48c485310e2217742f087372e7e3f24919916d11ba11b4159925ca31319349b385e32e8a244a5a5d7d1133e26a43ca89b11346193438b85310bc65cfc46e88bb8f621d823cac9a32fa2267c03a8077169626e438b85310f261e544d4860f0916178c92247958df25f444cf87930caa1e5433f86a90bc2265445d853d13192d2e4d197d32fa25af402d80590aae26744ca873721c246243808b4aad7b267c02d805913323abc39b879d0e46244c2ee89a9116e14c432396bcafa7268c37c97d100e601dc27b8513132a155c4ce91071ef2263238bc6830e2e598abe8d7d10a9e2642be8c5510a9a151c4dc8999182a2672be7c6810c5e1aa2be6c5fb22155f2e12b92ceaf931c141b983daaf8f281c50280369fff3ffc06545b78df616dab0ad6150cbe17dc77194548b6f17dc2db53bb81224eeabe2c38d23d9575602d95d4af8708b497688bd24da209abe0c1851dd9200e3798802a7ab109c46c93d525d95ca68f7901f098a47fa160d72900d90aee160861f05755efe1988824909719d442548b98cf222e2bd0c32503aa0ca2b7ed7a112255b7616a86f10bc94bb638392ec8d9312a438186c8a6531c24b7e525989564962988c5892db923ee3a98445120a23f4988978c8d8b162432693290ec1114e36186b70d7a1b1447d444d88a6185c22657bdab4e5d94b0b57a38ca2593aae6d7a311f949be37695cc917322e4bde86bb24dd5ef697c86b5117149d63279274af77229448a88a726fa5e62ae4c5df0bb20ea4ae4484b86ee209c116884b05795ee616a88150de25c2213bc2e504ee0d7a976c67325d95ede1b88cb08147028c01b54078c9a501ab23c7592c8d5c4e36386bf0d7251861b794472e26518422257b58c965a4a2dbc7170d065a6c2db85d8af671b042f248d78b12235aaa6c0512a995dee326826b2ef55ec633f935ca26f19f489b48bb8c9e22ec79556f78ea65bdaa0ec64d283a1d82bd6d7ad08b55ebe3269750af5b06c422f57a5af4a3caa9a0c66f0bda01349a057aba34a167c88957a984aa0b3abd3c3d52d355e969d59330af47494c99f4d178312345a927d34f249d438640d928321c15e7e1bd979eaf4335bc795579f84d62692bcec8fd2f374a24929979986de506abcbc6792f2b0dd49a552f5a5ea4d2aba6c64d0ed122ee45d974ca7fb13e49fe4f1b884a19dc40d8f1b11455e4e1b993350a615e4692d978f914a4f72a0dd34b0f02187ca0d5685ad0a137abc6c26b2cd1235e1dd864f11ad5e262549788af1705ec948511b89560eec26847678ece446a9fdc0f9027a4feabc4c4f9099550d63a78677084650d246bc48111ad5e1e21284ab0c9e0eec3a78589181a3c8c88388a3114235bc43588cd110a3cac228844b0ce21344125840f01c205242f847858c8e0eec2128f23092a1e12bc0c70324955df6335934aa68309ac162876126820afa93ec48b0ed2234493e573d8a6e3efa96cd2d90ed150369d58444a5df178cb9e45ed858a19bc3a686470b120db41358761120a23f448492d5116e233494487b525e25034b499617069a0e4c1cb824501b611a42f6941502964bbabbdc74d0b1259a44828760aea312aca6f5721ac9a228ab5ec5e32e7d563638296bcaa3b19243b446a38d46190a43ec4ab120623f4442934f09963d6c92d8407094210a443e490b92161f629d3c6652ea1459e1b792f925ea4eda870c6770ef930562138c149bbf241445b85ac983312042119166982f19fc56d45f1aa3a17c2606cf2329924e5a602c41507ed2ff6162935497e31c4c3a24bd58ca21afc35a8f8b1ed12f0e97e93dd0f02229435f8f6895b7) (ReplayFast.packedGroup 6 0x18f4372951282671ce439e81330dae18cc31d86e30b26015c02a805b156a11fc27a8a1126d62972099c7390b2600e42cb8265046e38f41328039026602060408342894707741ae41338b2600e43058265257e04cc0c3ccd9045a2e0a099c7390e7a16442ca95ed1c3d00e610b8187158a128c09984c10c6618ac01c8739272a03c43574039894600e426086330c5651dc74b418789461304319862b030e508ca3bc28d0d59508e01c8e96830f128c0218187284604cc13284a30162010c01c84c10c761b8c2c883410c1606c40cc80c3017e14b43a3939314f229144f7864d2c95508e251942301e251daa11d7e50265387ea948da88947130409984a32a76508c197863d0c560a7416194771c3e307c8c88b40a8ef04cc01c84c10dae18cc31d86e30c56164c39e939500ae015402d8963156a26e423f84f52b4e284452e964d107d387e25181330c5618f4a9d84c100720a8414e91031ad6387c23e94730e761e8c76c9477029a05246fe81a11b4951de01c8ed91d9e10340708e3b00a200ec099832f2a9a33e437886510892547c0248eb8a84718f431582cd05394e561a087392959128e1b0863d026618aca9d82a0839337146e3838f1b8504ce09981c92afa128c0d8950c8947128c0e483258c7a18ac14e41c9807213040e483249c0b02ec15041c98dca1b5c26084a3051a440c3e741338b26165c09994ff03910c9674b86a71d35072609994230dae1b940e483248267128c0998e038c5618f414d4133894604ca630c259046915ce124824d1c09128e36b86cf094654b43a244a3898218cc31584a32ab61ab2251c04729b61b5c319862b0d9e182c30687372a461abc0468971284504ce31e862b28ed00e609984c10dae1b3c2f080390e8a536c319862b0d5a508c0ab84a3153e31849c1857298c3011c12d93948ae718cc31585e109821ab434585930b2e53fca8785e12a8e508c17b86d70dca0c940e48572953f164c2ca84eb07ed128e36b85e100721b3c3a286330c561304356942302661a2c17b85930b2e022c1fe8419082a128ca7f81c92ab6543c2b9c2512aa215cc0a5892300a22a7c70b8e1301ca17142f84a9f8b3e07f47598eb101ca5662491ce030b3e38ba251c6d70dca164c2cb94d08267130436b86cf0bc200e43a087a30e8a04cc2c884a30a16334c67b86330c56178426086ad2846049c2c985911a6e1c1c69393b71206223497044a38072164426086d70d9e17843a286330c561ab4a1181570945179e2c9859729fd128e16582cd272500e62f0862b098218cc35682c3065e04cc260868b0c76164431585932a2a318402480391246008454f8ab10f461cec2f38761151e50144828909148227ac43587b507765d5c1cd8eb509463acaa8ac6d70dca1644551890106d216862d0876098c30b0c197859118c22cdc8c8951498c3098426081330bc251cc3d1873b1cee0cbc319863b0dca18ac32686ed18c2547e161951f16624644605551f85861b5c372844512121ed41cd83932aaa54bc1b4828d033a547c196553786da0e4aa8fc1e12acd54560c38c12aa272c541ae54738c6618ac35441338bc21304319862b02661aa2a11c5930b2e53fca1c413382662d022b9d5371bc104ce2f0863d0c5604cc2b9832f2a760a6c56082c3030e464460f4ec7aaaa37aa2b9c5730dae1b942c9859729fe1f3a2b9c4c10c6618ac35641338b2213043d186cf0bc21b5c37285970ae61d1409982212592022c0438329026e144a099cec715822b142608133051a354e0d897f482671b5c31e86e50c560a7488182cb06525e8409981df1aa53b1e26086d70dca164419292c91d8e440e31e862b053a0b2c73b4ec78dca1b5c1938ac1158a165c2ca80bb2c0515ce2c88d3d0b2a440c76381b1018631cc1e8857319bd440e56081869d8f54ec197863d0c56307cbf3829c90bf582469e44c18b22164c42f84c11d8e440c39e87392a76106c76d8ebb1da618eca399423187e3a6c2248ee1036235b2a39c63d0c56131477094731b513b1e42f84c12a9e1b5c3678ec72a261cfc3cf821b0b26337c5888cd928da241445b95c6aa271ceca8f8ee49d8f0cfc36b86e50dba16442c986cf1a6e334c10d8ee514ce143c28483ab1d8e171473b8e3c9b7f0b5417844c1afe213024a4cd8b098a39322f4c07f00ee1b5c37186e50dba1b3c0d181911b4d130642f86d70dc61b9436e85910b261b3c2f4951122061cf403f84c12a2e3b840c881cb039e069c0d18da68983217c2c985910bd254ec881841b2aa2105c1fe873d0bc2553c31e862b1a4e2a446968b310c8e19a476d8e211d8e084c10b8d3328da3a6c48288b70d260b0c164829d098206946ff44c1829a0e342608ead09ae0c4c6df45e9aa9e16442c985e91a4e545469645e990be3b94533954f0b261644a8f8d370bd22cdc5518a9f2a76388412584f7042e34f4a3686f1120622144a487470a1633dca8984a92d1a0bb426749498b222a8406989491bfe3b4c0f5849519f202fc6b6551faa7638842cf93831d75217e36b86e50d9e5f8ca8f885f0aee5fc610b87a483871b5c37186e50dba1b3c0e481c31b4d217e10b885eaa8b16442c980850106183a42fc7a52fe21e942c897e32a8a086c66985e10c7a18acbf9885f0b4e083c14d829d2feb0694a8657f392061d82bf8c21b19bd55162c985912fc6))) (q (ReplayFast.packedGroup 6 0x110e36b86e307ef015c02d84f485e703fc095400980123ada157c05526d900260048d97035e39fa082c1032615004e02a810480174e34aae400980120bcc734824d04923934aad8e1080130bcc7348147001236d407c80131abe0abc08e8d5300150abe1798e6905de38441498e7e802700246da80f9009e3acc1798e69028e352431985910c560384005811d05de3844aad92c92a5a393471794391d72551c356821705fe1a3c67c8ba91762110c15782a50d89002e07c804f1d660bcc7348147007a164c2ca87d90fbe4f6c96683fd2a8e100475883f709aa04b417b82ff154238ba004ceb305e639a40a3803d1306002c3ef8809001235dc02687b9100a2ac470882ef023a004c10a40a38b2e165402180a2956300246bb955b1c9a164496482ad1c5d0026759880900161f7c4c1805705e639a40a3803d0b222ac472680091c22011cab98dd1259254b473f8e2f1d720a4c58a8d5f271a2262004c00b0fbe3acc404898305e639a40a3803d05de0474004801327412ac61798e692ab63844ace81d31ba1202606d80e51aee071c6f8400b9aa600f4759898305e639a40a392cd0016001c40487cb1d6e52a40598e111abe556c0d381b12af9260e1fe840d0802260c75a489981be5572179c1170dc61b942cb859519fa38bc6c38e4d05e637c41c68ea1055a35dc02a8d4b1132010c0508ab1006d352e6c38e4d19fa38bc1798df1071a3a8415681d91aed0bce1798d53271a36946a58d5e9b4b55746e881911d6d23de07d88f69b0f22641468e7e913300f467e8e2f2a76384411f8da500a2361c73f8899033a3ada6a9ceb301c203946af8df11a97069473f4cfd84ae39da54fc2f72ad50bce3f382f31a9651ca179c03d1c5e014467e8d531b6a04f454f8da50f723acc07380e51c9a37c413082f29b4b3acc20695470e7a3ad26a9cd5303c63a826a9cd531c9a0e346f88d879cfe06a475b4d5384c205541a18cfd9c5e33f41898ea1056e07846bb4a9f848a2a7c75c4cfd85ee1f9c67e4d4b862e0bdc67ed56b1b692c5602882450f712a7e39c8eba93072a7c758460f84c61a9c30748f7828a0472260c17726150d4e31e862b1c0904ceac08e62807300e41b88132807300e44c1898502660da431e86e529222c541af413382663a6c09980391d5a08ee1b08386826700e42c9823b175e16445d684c10bc2085c5da864d0ec2241445b813305861a9c1a98bb2826718f431580390b2208ec5d68217176a13042f088f70ec224146b785a7041e0a740998d5291ef130401c823b1a96178401c8593175e16445d686ed2ece083c70182c30d4e2ecc2d0c669285913062d080390476260c4c284c100720e1c73d45a1807208ec5698593175e16445d68cfd0bc62ecc3ce8bb5007208ec2c98baf0b222eb42f18bb30dae04cc367874509ee1d844818885120a35bc319863b0c561ab416185a127065eb45b288f7170533f601c823b19fa352e10b8bb499fb00e411d8591175a3a5c3b089051ade169c1078cfd007204cc7398ad299fb06bc76f42378b26165c12a8236967751bc7b24105808a165c2ca80a5020a00da558c1df02292a862c9859704b208da1a9c6690d2508ee2c98597007208ec1a983871c5608b40998e6506622cea1a9c6e52202164c2cb803904762a8471583531c512a8601c85931c7a08b45588b14826700e4a89813290470fd475f4133aa4204ca355c6ab0822103c76546aba8263b621facecf0b8a38d2179c15d0685061e21f83d0826754ec6ed8133065e00e431985910c560fd45d68187022e44c459b826105a61aac3ce8d3d0de2208c17941879b4a1cec6d280390b220fd45d685931a6e2a84a39813308fa554471d81871bb61a2c669821b1a4e361c70994d11a96368426484c31dae1dbc69e93b70be6240c4649349100a0b4c67e54d1898a14046d1941103da06a46c24e139b0e365c75a81491d6e50440f681a91be1361e20584111d6933f667e8d872b1638dc2628d8899fb3844ac58e2e87eb36942c98187007251cc49194d122620fd470985c50dae1b8c39d8cd9043654546968eb509f233f4af384f4a9a318cc31581331bb6098435654738b26165ca7e43f59bb636943d18da5007238ec0c394d1284651cc1fa95138112022c1a143f58b2616541fb855307e951ce29f97eca84718ec31597ac9c273ac42cf8e129c7754eca1194731c76061c2c89477035a067cbf68dfb2a5e349aa11ce3b030e54eca119512aa2b167c6c3ce1b098a361aa89c59119a6554c73f54739bb61e8c6d24e3b8e7636966ed813328e5061e0998ee50e76544c31e862b04ba098414d81331db23ae431e862b04c2097414e8133030e06ac6d241878266095c71d80390b26061aa89c1331d723b6401c85930b2e08dc71d8343026600e42c981591b4a061e2628186a9a31e746ed4e3d930a08b455a4ddbaa7638f46ed97dd2fe1376e6ed81331d2d376e71e813329a21dbc0ce81af0f4a1cec2b497dd1d723b646ed953f1b49534671e8133042e1e94bee8edea95b549c6c24e5b9dca3aec2cf8e209c7b396c2c980390b2e098411b81330b223b9475d8e211c7a167c69b822d1759396e09985911dca3aec7108e5b0b3e0b1469d4133807209940998d81068551de31e862b0541508e7468e7f098a36424a4c9491ca54dae6d4953f1bb9387ea9f8dc48983) (q (ReplayFast.packedGroup 6 0x389692997969c270dec40a4e118cae117a702c22d2f9137f61b096309beb0b4c6b94df1922622dcb954ded8cd61a4a6a8c6551aa137963b785810f49375ebdd8f689ba746942248f3e8b7b011c02485bc8bcb0b642f24dd18de65e1a6e2c223046536ee0278dd09b734c0c9a24da58e2217ec39f4da186e616d26cfc2ed09a1366e212912e9b07013c7fe4d7b9ede48b422492449aef1afc9ad4d738b124f0a6b8c6490ec935ae328902e9acf1bbcb514d658dde1924ba84d638c9249f22dec6fb0b79357e1ee92de9aaf1bcc7f34d518f3a527a6a6c649266d352629d97549247016402b86e70db20cb21e6c41307992206a54880b901656723e3c0db05f11296384971a855f129403282af033e06b46fd42af894a0abc0c680650f8e2202157c4a500ca1b8c3728115055e220437186e5022a12940d38923055e069c6be492381b63b32440cd7301b637da3e3c4a500861b8c37280551abe0aba355d56f1bc90abe02185970b2a0aba2f4c4c501dd129625280e101aa35ec03281cf1bed13a600483b10b3e248ca8782ff1b5d12960328d4f094a073c6a644a581b63592032c0652a9508dea2d88e280cb039411b828d1d11018e032806310ae17ba1a9c39f07bd08de07180e51ca1070e07d92c2830f10049664013880a4b32004c00927060024b5a8012820b3894144847c8027004c6ed8105002608f473b4105aa7611f2009cddb0012070c3558013009216442ca81871d9608dcaa4953b1ace065c6eb8e471b7604140d78352846f061c6a48ec1046e004c76580e51db255846d0803d28e2358a11bc0090b22289c6ed832f1bda35440c38d6700263b2c07286ab1b6a17a421f82371bae5594ab4423783861aac0c38ded1ace376c1978d511b6a17a421f80131d9603940cb95610f8d061e009818703da004c0c38ddb00121aac6a48db51ad605342c88595094a00f43dc938d07a200240e180130ad6053421f84591aca08dc2ea81db1af5129600981870ad6376c00481c30d5635246da814d065e16442ca954907a235dc6a88d65087e127e27487b8830f00242c88595030e00240e180130b2216546f881c300121aac6ed8d6b1a92127c6da8013029a0cbc6dc8da51aa2355c3dc806d271a2204ab484a51b36065c6e944a59ae254846bb8197010a022c252868b0d1e0b3c6e24d719b3e360c23581db1ae1355e6da8013029a0cbc6a8806d1102355a6d2cda5001136e63558ddb1a9236d4009814d007a1ffc6b1c7fb1b71355e6b28d63094a11ac345868f1a9a355c07694809b7307bc009449f9b6a004c0a6832f001201242c885952a420f4403b84592a9635443dc806d271a220424f8ebf1aca55a46ea80b50baa4a7c6bd84d72ae636e26a8c03f007635426dac7cd1b6a36da6f8d5492a9535ae0048591144e004c76780e52a8605343558ec500a637b46b5803b2bf537b600481c31b4b16442ca95489b0f03ec3df4d779b3e065c6ea4d499a92002211bc01300120374ab88237012600ec2c8859528e21f246f64d5984ca4d826a8cd512a763562082c0570209354e1c78e6e95fb053409f8dba8f9b014c0288e308c1f369476145e99aa600220e1c7cd001102960a58e6e8027004c0e78013038600246be81a70bd1004e0e180090b2216546b995ed002502862c885930c1d004e6fe8afd1bc2092c01f8df7081e02949c18df9014237940738013227e35da009c0131b861f246fd85910b2a55241e88d4f087e024cad740a18b2a37dc05080e11a9e1644aa48dfa81432bf46f085e71bc602949c18df9002637f46fb840f049600fc02a80490b2e16546c38d4f014200dc07b81031b5a050cbad82f705fe379c13091309b0f378c0288dc31bfa37dc2078de1049600fc2c885950126361c3dc938d1bdb57cc1e84d87a70637e40a18d779daa36b2052cdfd1bee103c6c28d771a9e03846c380a5028e05246f397711bf1029657e8de10bce378c0288dfd049600fc02485910b2a1ee49c680a51b86061cab440a58bce378c02a85970b2a0294ab980371b5a03dcbad830303b237b26c3cd7715fa0c926bbc0550b2a165c02480a1006e1b8c37281e11abf0fd408a4afdaa7637c2411c05319f11f3631d8d5e8983099495f41c38012070c6c3859308ce3b246fa846b1bed070e00485910386361c5138df487eb05d426042378b22289c75f41c380121f346fb81c3033e068cbf541c3ad6a3b3c20283d51b3e070c75283f502ba208c0798237056e38d211bc049255a08dc20c82f7062e3b2c6dc94690fce4e3470248239d4a0ac472843f59d4a18ec1ea8633018a11fc73683f5071239421face6d1b3e012436b85930d9e556c70b82ef15fa24d41fa82550e8a10649d841c39b3e18ec31980c508fe164c2cb8e1129fe208c2c98a03009235dc0e14e11807a3b3c02680c51ca2556412793831d9605243ff87c91c0b16442ca83d11d9a10fc22c85d51ac937c69c18ddb8dae1b3c3a24dd1827a5d8a6dac31728e51f3600484011b0e37ecb5a80db0b221654a9083d1087e11646a78091016a1f3444084a10d1651bcabb4d879b0e00226d2ced709ae36f26cbc4a909a1361e6bb80c52fd617a6a9081cb0bd135de31d81a71abf498c6a9c5910b2a0f426a5cee52fde3b4a6a4c591144d33f6376941c9563015c08580a2954304ac3f6898391361412404c0dd1c59) (ReplayFast.packedGroup 6 0x4964b764a0f8df24bfa3bcc6f90ef11c6e38d966286370d9418d4a09a5822912502c601154527f6314862f08fd1b2e36586d109e927c638984f493d73c8ca648f2a910307f444049e5801235742248ea493bf195ca734865880a134a24fc03b093d070e06b81c287bf1f5443280cb00220f7a4eac03b01c21eea4e8c25d29d2505a4e0c407008203940a587b893771f84a0b49b581ba03947b349a78e2a1d1245fc71f026e13d22e3c5c7117e11ba4abc323273a0c9a4a1c0dd2ad124ce203840f244924b6211866d08dd16f615882ad22c516e67d28f9b05563ee22a5c54b21ca0e24869454b871e473a269c03f27dd13360a1812a88e312542418bd0868f134c35c84cc854f185c3b242a58f461ac203ec01b011a463c131874080f7194c300945480f353fc19440498036015c9f24047a42e3d5c224920e80871bbc7c596068043010422484072259006e496801b00f60a942f0801b008e012402180210b722752010c01b0086255c4dd802113be1924499946d120a22dcb49848b13a20b14152807900fa0b3c4a1804700921e6cbd542a58042006c152804313bd0a9600d8933125a011403dc9e5008701e403e8021059e010c02380490cca257c14e40459bbe51b200fcfd124420adc8ba401b803e255c00d8021140a19bc4968a090ca224cc1a3946d058a241445b8695092a27f410d89f0803f008403c8043009201f400f8045059e374a022c957003600841628a04803f255c00d8021140a0b1403c802100fa522200dc94312660084496801f156e1bc400d84811502152c2a28a531f2229aa00dc021125a007c55b865112661bc43a6867b00f2255c4a1801b01a201ec022807d054a11c47bb8d7905de3efc7d4890511fa59acb7b82cf0686269c7d18381054e3eda238c01f004224b455b865112661bc43a6847105620ad42de96eb0f7916f6010807900fa0b3c7274471804224b455b8651128624ccadf9691134d0a96010892d156e194449986f10e9a19ec03c89571286006c06880471c2a3e4c7df890511fa59acb7b82b5134e0e0c892401f80f200844ab89430036034400f804700fa120c15284711c2a38647c985bd224a569488482cf055a44322dec64b05620ad49aa96eb11b511c6010847100f2011403e82cf058a402a238c933004201e403e82ef08e20b3c162917c88e311c4010892d00f201f416782c50b7a46c454d87390b3e46ba238c02100f2012403e82cf058a467a152c64b12661d3437884450906192c33d842300f2255c4a1801b01a224cc00f807d120a23f441488b70d2a1a442f089b508e235e41ea96eb2d360a9411a8f98936b120c3258045003e011c03e82b105520ab4b758e331d46367470a92cf06220bbc735495f8c82117a4abc56512870d1c0108abb126601e403e82cf128525460ce91b892870d1c4968ac128da23f494495a71bfa26d249bc3772b7d24ce1a3895f0aca00844a8892d12ae192449989c11286122cb4988dd0f62547449b49c1868e15444af4021868e00844e0895e93370db4adf407f85aa5c24ad34021925a0d1c010899b15810086024889f068e01ec03c804300fa01fc37889c127262904326802113d6195cbae8a0f2ea229d4516c43108bd00861a3807d00f601e403f8049113e4e4c32680390de224b42228659120a23f4010886b25121e8cad38a8f136a5d5c9608a0f116229d24e0c92d13371e6471e484b84d6212a496c07900fa0d9cb18898f059d2496bab92dd103523ae11692ec8b77198c3b8434780f201f41a382cf125a16ea3bac6f90f3e1dd2426c64706ea19e49b19303266916ee426834700f2010c023807d11d60b3c88985bb1e4123ae4928347058a2ada426c925068e2adc16288eb124a0d1c55b8079008a011c024807d059e0dd4807895705de0e4c2de884d153622dc32397ab1bd923ae47585bb924a0d1c55b877b00f201f416787a5058a16ec02480452012403480584490a7227922ddc925068e2adc162877b0f4a01e403e82cf124a012451d85bb133613142bb91a2935b4eb40f7499b809246848d9853913ca11248d545bb8086011c02487370b021cb42dd845d153627941dd91a291d724941a38ab70ef601e40228043009201f416787a5058a3bdc79b8a3b098a3cec2c08f3c87b30b54a184347868e24944c796310cb200841ec86a711d609cc4d648eb931e24944ab826b06f619e449282d52b4e50c441f86ff0e024b544758aac931f195437c898e868f19e4492836706ea0d1c4ab881506334df418c4347924a0d1a4c9c2ef201d263e3ce8772925b0d9cb18492593821a2c492892d124a270432488b9132628b4218842d133638ec4c74a2d924a1994a02492d80f2010c023807d0cca09cc167829c924b0dd449689250de227044cbd707131323f4929977c925b59d449649259382249449b86ef0b6924b64e08649117224b41ba89c113264cc447e9253120a22dc3778649266e4bec2988703132e0b142d693550bc20fc44c748b986f622e2496c9c10c9226241bd95bf1259285e3d89706938338bc50b89c1144b19447148444942f1bc449b49c19c5e28cc4e083750092285c326889f1449285e49b86f126ee010c024975d0e0227c451695bf2646164c33e89932bc6285a726c67d2f9938f632c8020917309ac45c4a339c5e28ca71dc6ef2ea138be9db8e2991fa)))) (q (q (ReplayFast.packedGroup 6 0x451e07087af0ffe4ee43e495cb090202d289ed147227a093c1209152a27b451c89e82452301451e1218251049a451aa09c203258950160ab8f98a3bf0944a3a4015802a0cc457c401599362f441f58b6c801f02dc262800f002a477a9fbcc2b1876206c62953ef8dee01fa9f0d2431eda112491545bb8f261be49f085baa7cb07443c853e18f261be40d493d6a7b33e9c23591a8a02b3dec2359034800f101c0034fe9a02a3dec7f08fdd200205047f453c3a336522c90e53b18ea609ac33795f72d25186e30d96c2a75b0f5c23753ab8c925302980c8df2e7d23ce33988f2a07f12b481f97688d23192c45b886b08965cec3484c178f32305a75cceb926014e863788f42a73b0db49be9736a6b34d6499f525d8ea21254212869511ba4c74b98925ca72703fc2068aa0a6f718ec319847ea6eb11aca2087d707c14db601e9458a6c715acb47535d8406173402c841b0b6209ec75c95c0a6ab057c28953418e9a5b7a51dc2d50de228ea229c36d08a544a627c92872de1409e89491cb05de409a99cc52303cd4c56016931495a70b5416c8ad297171c14380870317154ca62b590aea64715ac81c531b81da02327f4c2ff08f13bee81c8ff10ad640ea779cfe91df603947794fe981c203747f4531980ae0164191531580560ba2989c8ab0add129616984a4a61f4a1cbbe530b8cd64bfe3819028a5eb1bcc37b8b369e9b3d3479152e988e24f64603447188e22efc2458bb6a16f425c857868f216d4b7e3828304a5bb178451552bf92224cd2958c59f08165042957cb5105a62b7a956c3650ee94a9e30b86b90a2d4a7e73188a0a4fb0b541a448d18ae223443b24257a59e095c12c87409f830eec7e09396955b0dcc38282d9155a511c47e87648d931bdc16a86c89e1f1c3c787937f2fc21d0293bd07708923c2a939cf01089240e2937cf1d21d2112487a52598ca252fc7b8525185aa35ca926c5f52dcd48b638f871d1e4d45de1d383ce87d3098412e82988093095418b804925420fa48bb52258076037c9664aa182862a8290bc0e12ad13d5e1ae949d0dca0b9c7ab52118a6a4a6a30dc61d0c365bba8efd5ad089252328e7c0ff02d946ce2c886fb0dd146aeb659162a343458c3c0934b114a4f828cfc9eb2422441a8ccc65f28a9463e0ad95d0a3131c148b188a50e9e12ac28b861d0c424be4bc1890ea30f049c9705163922a4f3a47dc36d11f544fe35d9706869b0db41a6512d86ce263a892c2532cb9446e32a879d29cd3706ae580912909205693b95ca819f09d405d8177019d11a632c94e688a70e5c6e08814869b114c135874d0c9219bc1628765120a23f448492d5116e233494487b507ca0af4b499617069a0e5c1c980db08d20914b11510d8ca61804356465d8ea25d8205ec0bd0cb944263918a64a1c758ec9ae502f8e1e1d0a805c6ef1fce477cb83500984ba0d0a802c36f25f2243c93688f98f621d8c35d88f89cd7120c7354ffd86da4ba27dcc3732e453d7629d8d509dfb0b343584eada2024acc1738eba955723c49878eae94cb43c4b064a2b865e10e24a6c37d1d5920864a6882114ca3ee4555853513b3198c3bc494d9f720d9c555482193b214c44a682d5007e00f451584ab0dee595441082f4954b4d3c79149d99f722aac13983650076010401e894d154a2764061853d08c63bf47ae9597285d2a967dc8aab145612ac37b9655110e21ac01d8041084a1144325944f15493f9e25596549f7300fc01e8a2b0dde25349db8903110a207cb2a86c705e93ea6326876127563ea27dbc03b008258aa7d4c03f00821bb42d4489981fe05aa439c2ff2cb1032606f8241019222621fac70707ba19cc21384ad10e611ba00dc01b07e93e9600d91889f37006ca4a4f99803657527c9c01b24a13e2e00d92ae9eef006cb564f5780364dea32ec01b0cb93cf600d96449e6f006cb2f43ef80360fba50fc01b143d3c8600d918e82ff006c0bf430180360c0249cc01b12713bde00d950a8a53006c2944ee580364c6a76cc01b27ed23d600d88f49b4f006c6d34ecf80364c523a3c01b0e8d25de00d89769d83006c9d848e18036238275fc01b24992a1e00d8a869d77006c99c4eb980364c6275bc01b26153ad600d92ac9d67006c9584eb180364a9a01bc01b006d023600d808c9d5b08b475246e180361b8417382e504e64dea752d2ed261e5c7a750c23925963a2612c84389cff186430f92f5088939ee33b87030efa49cc3304e778d0608d2739c141025139b61b693409cd71944b9e4e698e9a5d4a0c3c053030d398e3a892588d8b1d343624e51807e5532727c6f32f5d38f63a8978c9bfb1bb46fe46698c8e19a2432c05310c926ee9c189ba925b120c49647c7809a1f1a719c64d24dd38be3788dbe9c3318dcae44e158de6446a1f5c3772651004609e801086a70ffc1a942e3896e0faa09ac2e3026937f63a693129bbf1bbcb884dd38ea24dd26cec0352c0919a633493629af31bc4b5c4d5d8c5e5b42560c7512cd12aee32994568d1b1d443464ab7a1c64662556c3732bdd2a6e0a19186823b192cb2940218036107413193b0802303e408e4007889240143e480b5000e00440104a8f874e57b2540c5d10755061e072818694eb11244a14a6ba1ba0e2c8e24a538f6249b416a946b0c320d22520d5cd1f7d28ee38194609467189431187510956) (q (ReplayFast.packedGroup 6 0x3dbc3478f66a223490c8dc868f249143f67e782b1243d40e681c90af28f63d9a879c2c507c9352e34585930b225f7c6a550938d161544a43928d059e15442ae900d212543260288ef91e7e46948c190970486454a849c0ab2e8940361b3853e9e8344cc8ef90369e6703b403e4eb9a8e646c272ad0fd2199257e027803d0f721ebc3ed93db002255ac1988f331c8e423a459c63112bd115e9c1845690a34e0c14144778a4614fa142c433015d0a0e315863b08b502ae05580c30505045637286e302290546081815085071e6c3c9872d0e761cdc05582850eae1e2c3c4828322ba5a6cb1c847726aa0a442ae8eb8852309fc14892bc8507521c345828303360634975885085071594a008757050649ec459855d0a7e214491482891ca922ce14a8757050649eca4381a7039622ca72acc2923de48142cf911e91671a2c9758719047244744594283ad320ed414140ab850a1a2c2bd928d290e02ac16791c881571cb43ab9109015522ce16291ac815715ec3c9872d290e4a343c48787050a1a2c72a855d0a7e199480681b31e821a2c29f86650eae02ac0899487251a106422a88b30a26190c3748073059e09c414c8037078e5172806c665290e4a34a1c8f4188be0b3c8df4e55837a23d60e281ba850b0a1439b88f5051a06c472a48f58f36521c94682850d160b3c47a45b98ff64654afd43b588325842142c79b05090a5e0ab9458850b4a34142818f0e761cdca43868b059e1e2c0ce8850850b1e241da8297050a0a4c14687930e5a1c8c39d87570c863d040ab95f5295e04e42ae81e1075a030c374853f063a06ac2dc900c9e831e2c7a0500da01a4444849917f110245127a0c3b5034a3d02834d681156e0e348e54f41a17e079a75cc53f10a33ae44284e77840639da1dac789076928b61c6838f1e8117b607c943c876b0ed42f6868b251a1994516873724f6521c39687230eae117c83482cf22a141a683491388bdb1e4c2f6855d0a7d210e1478842a18f0db497445eda51a1a2c3c58737076a49eca4387930e5a1c8c39d875709ee432488481b526aa10548ae855d218e072c0e782cf036a0d8438c82390cde16e42f64477a2ba11da864d27b290e0a0489c852720d30eb401895e49d732adc83491d690a3432487943b58e6e1cec391872d2872463c20c875725ae144c039815726f64664513969b10a200d4a4383a700663ae43c5895707694dee3ab828108aa06d296bc4192d320f2c8cc83a5050116f6131931a8b7316f42dc50d7aa364dea499c93321ad433e86790d6a453433c879522384fe0a443214c2998523264614848318b14726315863d053d46fe31792d69fcb18a4b744fa39f463f9214ac41507f10a061408294a37b0bbc728515f8b12162c69b514b9746122c5b9505ba0b646f4181914aa2a318bcb304ef5858a114a2f6d62f03d2069477a85ed0d2a23743d8915f28da114c8a8519588161014911511d8d164ba4162836d0bda01048ca50cfa08646fa834d0692d014056867911d202941a63479068a23b0e3c1c691c8a03746fc80d82ef2239477e17791d6a39b06d48b0c28d036d404609b83b49faf40447eb515fac5e1d948b045eda1f211c422985ed06da014c028915ea2c32c0459c8b2507ea2c622f6c4711e7258bc2f697bc9b0f05146c351518a622fd45ec83f5180117b623891910bda052c8ef94989df300f4020803b1df144e6af2945d29513c661b684709ddf3bbc78c5115a4620ffc9145043871647927f2d0431faa05047f250f98d165b3c2459724a0d30e341c791cc9ddf038c7774f199dde039c06f8f189deb00f401f803b1de9417688a824904a244e2829d053239241a417f9160a0a743e482e82fb20a543e617e830322a142fe2b28e568e331c644ab4eb7849a090485f4115822a3ada1dac59507694326864868f21f124cea4f91be8ff703940f787fb0ffa1ffc0c38932a0a3013c828469981c61a62a34d4690d3140461c7838d20213e8e0a28fa2a8d3039ca3454a98b2e1ba2a4fc38f2315476e0c08036a0a3014c0289050a22b445412591daa92b201410c548d892a122c4de45ed8d164ba424a848b185217b4616548981c2039478e4f8781ca3e1a821c147028a04f482154859ece57647e4531b80aa4c6a9c3c0d31dce01540465197a12e3cfc53a91a488ef11dcb4d50c78aca1e92820c2ff0679400e8019245080a48ca801c40f080248ea7c6cfa7287e3cfa79cc49d0932123c6134eef9dde03740728f389ddf3c4407090c69dcf3bbc7c680e101b63b9a7c6cf1901aa3e32777c0dd01ca035c7774fd79fae400a80ad17d0716465a7f4d0151fd1401e82090771efe51048384fd78716401a7d1c14b027e3f5a7c3c0d71f911a669c38f871f451a5e34c86110d2d52068c190cd0716466aa3acb8b25f1070e7d390cd201e070c84b44618c5a18fc2305473a3b20e3c87a5471aac63dc2823c145208d51a606c8f8ca46b100491a546180b6104c046545b82aa0c5c09c412d81f204b2823c149027a411a7edc13f029a3f6a009c05300255166085813893831f6c4e0527b8cbe0ef637d927a801b0514adb8d870fbe003442d83bca8af1a2c3d254558b8a0bfc4bd543982be574231ac7570c6a18b43aa87a50e6e1ab2a0ec37b06fa2d128c0c36b1735454e20395de8faf18ac31d845e86a711aca2087d706a5) (ReplayFast.packedGroup 6 0x157e40a8e5b0abe0dbc5ff455f86de12ac2af8bd69cb7205437788d717fe324c9db867710eb39fc43a4815902a347a46bc75f1123243c8d04815895632b42afd4dd276d13966a28cdb1836347425597bb1eb6158465544618ca256fa219cf85276d10be33b88d6874b4c1cbab428f8c023cd47d2423b8956132c4418885269e240c40d8761194900ce0198217112200cc143863b0c5600241d897ad047616442c9868b0a163d941478edf1d9a5fb42af8c28851f155429f423b8d161e94769800907621b5c2c885930d9e1a2c285850d04763d9486b8e5b185100ce1b380328477015479940338ac200ca054c42d2f5900ce01980a904750736803914b091630ba054c89101da015434584d5050e51bc0688f21051e0d84017802b02ee02a4b19960d0aae40348e681c7039a3d0487c8f19204d08ee01988910d160a1c1468361074a08ec39687a50e761cdca4d87572d324424217847121f245141b69026885f41748eb8fc71ec644cc9209227206e013406a840b028e0bbc9b6423b86c208ec9218f19243d08ee1b0836904760e1488f924284770d8414682c309aa08ec9218f6d1f9e0bdc09b8f3908e243e4048907d23220cec05993a9025d0e962ab853e80672244345803301da0344167828f043e00bc21996192f5900ce448868b1dde10bc01981a508ba10642c38f9b00420e92217c8910e6e142c1439263051a4664217964080673bbc26a803309c640f40cc819509ce2052019ceef1ec2118422e841909ca07740da90c900653d8614688909ddf1a2c0d4819d207a3bbc3c587a49ddf06a40d88ee7033a06bc21f84d509ce138c85b8f610f1a1fdc3e281ef1dde521405c840109163c04785907f1de120567e79239248611ac40a4d718c924c146b845bf8c9216fc6b8500daf5a14fa77cd4230a7d224677c81a91121401e24a914a8e931d2415582b11f393f7694287649f1b10049ba462d8c5a18fc22f4f618f1a4ee49ed90070256238c07f8fe09123139c4484eefa15a55a47b0485190a25172448cef9033a224272acfdd20be41b48259055080e46f2448cef91122155c80648919caa1cf477c81af03621cdc26a843f09c63bbc44890b720ea07941628f8ca0eb152c7eb90591e7e41d484b48919ece41dc87a8891215d42de7f88f1d21064abc8244fe99fe2434c82490bd1fd20bbcb2c4e559df206a472a507f91c60f7c3f54e5589ce3be40ce91df1ca93dbe3fb87f927b64e34a25812a9cab3be472a81b11edd395672a84d5216e41fc448c13f01fe04ac44887e6a0eb2024471849520e9477e2b191dea55f238c9d49568a45303fca9a520587624d7a8efcef90ede515a425c2c51095473e79e83268dc31b94370400781c2001a8cac14523292b4e56992ae9fb71924b9f412d827a04b2304c1451fb5087e304821e9cef094c73b42e3886a0b8a8e5c66f26853c6e3a78f1aa3930224bb9417f8cbe05fa2e3c6730b8d127e06e849ea35b1bc4a2f519581ba4eea180c75b0601287e3208a1ea29732842418c5ea1331c0498b4993a22642644c99182a22b1d9437796e29df33be4ba25075a752250a7a0cf4120e90e96931821f074941d681b93f920e90e961d29618a07b139c0f348159eda40f47e7907d102a238a7c6d1b127b23e32874c54b2901426682c93f9201d3be6396868b0ac63be2809c099239d3be694d87a49d734bec9818dec9d6f0514809421f843e46626a5d4b30d291dce37c87729953036c0738fa692d732a42138d1892cb19242df970690a316c44b54043884a010a3c6c145027e3f72055c55101551dc60b085128b77035c06e8ef08583122c24d82c081571dc42dd80ab03ba071439e841d09ee1a2ca43928d059e1a2c6a547718ee2030c3b885bb0156077438787910f1a13dc34584650832144c0b093ed1a951dc638780ab0b7607743c886290aba1a2ca43928d059e452c37c8773033a1dc23c6c1c50b7716ec4b285751d6e3ae43c690988067214477c8032a1331d5c428909921931cc453250998eae214428780ab1df2030c01945b98ff657ec2dc91149fd3434c82482ff218100ce22e83cf0066583277cc6fb21253ae64b285bb0aea52f4ae74eb78b76030c4b285750afa06d24b2c965018616ea734c6ef1cd1352e2a593c3219a0e2c8c149658b7615942ae91ad0156521c345928d059e46548e4878f03c607941c28eb712ca352a75bc665231e06bc8df845e9a971994345928d290e0b3c05581b31a9622ccbd6829d085e3b8c18a90511df23e8c75c8eb71fd20b1c1c78f4723a6454c84c4fe9a192452275bd0e91e3a43348418eb722a5352e33280ab290e1a2c94682cf1a961d5c22a919d0c860a04b9a8eef1d723fa41629113212e460c4409148a3935a4433291950e1e4a34a4389a30eae4dfc3c8863908ca10642898ef702ae1c640f380d1005e00ac98a83cf097e46ca8d6c0ab232a11748c781b4a32b1c3ca1c846527c9369e36786e50dc6369a8bfc665053d41fe83f90590d1e41da8aec0c303691a6634c9468a1271d0487894168b77424c055868b0aba1544a43928d059e16ec0ad8513083a457488845bb8aba154434580ab290e4a3416785bb212606dc8aec53f22a31be49eb45bb81564d542dd841d229714fc888514586d20e141c1911fa1f211c46bc914b058a4476198919080fb03c403e4f6f9e7e))) (q (ReplayFast.packedGroup 6 0x253466b505f8cd64c5a825c2d5299d40f63a992508c4f19ac313501182f614b278ac49522510d2e4ec834b1e29375e0e68d308697375c7c5834a9cff087403d4819a56a3bfa1a5ce7f1bae5ac42ad834b17da302c6048bbf17a23abc48787b126622f821a5cdd702f606dc2ad96b11cfe47fc86d90a11daa419440c901119e2317c66684d723ea46741a591eea0232ab4ac880e523f520666778c5d1996135c8fa919d23de227c40c50078da21b6439f4fef9f4a1cfa7ebced503cd3ee612592b09ec709c401b4f61849e4b327a0c30f134d3c663ac93569baf375c78ac7a5240d3c269f690ba9baf375c2b3875b04e619643708f5703ba4a4a782cf71114a458a77cc71514b10a3e305828e9baf375c73fd1ff21b615ac8fd4dd79bae436c73f8cef165e34cc762c70307b139fe73f80cd166139fe1b78aad23d249940f181e520ca5abc7d94dd797da302c6048bf92f022f826dbc65926753246638848119592ade55b906921a1186e255861a991f301c1b78d30945b1074356440b8012102c1ff8ec48bb7288c53e83bb13a503062ed82170181257e0048041055e36f40278a2c8bb7155c060859309aa139c271895f0e6e1cec2ed8c8f00b2536c71c8dbd1d863b7ca2a8e70991f36dc15780090082006c6de8ec31dbe39c46ec83ff04a228b60a080ff1ff5264e9b397990a61257e0608ee10bb7142c06095211df11396382837305a6377a118c231006d03061b0856306ce03020bbc6810f29030627280c10a1a142c2ab895f02ee22242ed8a1b054e28f20bbc50b0a1a0304272855712be0b2c16688891f32176c726836f02ee4edc15388fd14d2494c9b3417794e246ac0bb89e711762832054c3b10151257e285850d0182139444485db158a03344b1488985960b340464875af76206a060c56301812146ad39381103520d6328848111a120661dd8d248e4f14f46a846c78eca4a9c3b146358de22c222d1c7051f7103061b080c08a971d3c380911926cd08ee338909881830d9c73f80c10aae08ea1d2cbcb155a2d9a11dc23b074a152c2d182a718ee03d4619865111710a9eb89836f23425eec48785170f620a9a2d1cbdf1796276c07a853117724bf49b3454b8ac231f21d2c677074a3cd45ef836f200a3c5c35a86c12736243a1d2cbe719825eec7ad86bf0d8e50c211dccdf17d22c44066c6f12c1d03062ab8e7f019a030427b823b074a152c37793b7120623f444292530b460dbcb89933509960ec444f863513b630941dd8c8e8c6b31441dd8d0e8b472f3c4ed8b4a8a970e9464a86590d021ab439b8818874b0e94219c75f121e0dd48d043a589560e946eb856118590e962b08bd8847713dc32b80f5047632545e793b706de23f49299335074a324211dc65704762f6492587010a620e9633e85fb0d5908ee255836f2f76458c8d085171112243c312842124da0d24bd686bb274503d67848737026903060668677018203d468583a517f103d640d8f352f763022060c0cd0cee13dc06080f50476120462a8bbd074b1bbc9db836f10e903d640d940b1e6a5eec5e340c1819a39fc27b86570182180444f83b101ea19dcb5284331a320e949b386c70d7620d2060ce7f019a030427b86570e6e03d439686770e2618d435686370cfa5eb41d89619096e1ba416883a508671bbc9db890311fa2214929930d09950e966008f191a3108ee219856d180222ac1b7972681eb04340bb40c18d62183439e86570b4607ec28687130a16135435786372f5a2a3c14790c90e4e07cc06080f509ce07944ab854b10a2264a0bbc81b21c25eec069c7010a61033627b8e7f02ee1cdc06680d31ec61a0482b40d3826a325c65784ab01a61bbc9db9205113d04d632b96be81a7195c35686370d025eb465783b10475033673f84f7019a34cc6058d0d0dde12ac9db8903110a132c1d8889f2ef6349a066ce7f09ee033409a8d2118ae034c9db8651113e24141d89748826b206ca0588a5277e31ca069cd211a2a315c1d293b6819b119c0bb87371cfe143428584f70cae3d8403d889f07620f1c10f86350d5a5a9476480cd011a2b1453c86ef1ea5033610f843f1e821cec39b84f700e2034c0f980c101ea51f4066819d035e087411a8037227a57d409a8fa320a20e1c80a848719f2257c7f791811e29257e5168fd712be3c127b0ce7f0cae3d040bb87370e5a1c4c27b86350d5a18dcbd683b12c3212dc37482d11ec24edc7e3c8fd25123db61b697369ec3348469e86f31ea505de0bb8e7f0a1a13dc7b085611ec7325c65792c1185d3d867848c97195e284425586ef276e240c44284cb0762393c7d286b09c9f195c06084650d5d0d2e1dd889f1a4d05de73f8f610a7e1ac40fd850d0e26142c398873d0c1a17ec3008e4f1f4a3e6c32c80bf14ca06d40bb817521da059497a8e4f1e820b44373945d053a099c95c8271069e00dc174884120220c8c452836910360d2c6904f618a1a13dc35886011c9e195c2f08fa501821abc23283b11ec1393e5628aa31c9e29e27b0c4671ec234f468a823b8dde08ea7b0c6f31ea633f46904f5389563d4c40d4f419806307c79cd3cd10353cd698f93210ec53cce92992789e331c04a184eef8bee49ea73fc36109cb00cc1b3855709c9396e2b787b322c5157e1b9918889cb13942b0855f19ba31ec5f28cbf084e5c4c40ad7bb0a2d) (q (ReplayFast.packedGroup 6 0x36c66c68e6f2a7e371a082c5732a760414a3b4dafaa7651da6d6ce312b3e38da533cdaf047e36c2082c57314ce3b2c2b481ad0b0a1ce4a9d8ed50c7a18ac08285e70535041657e82af020a36b26e5cde1047e378a533c5731b9637e45338577037937e62b48dcb0e7250e26e5d53b1b96299c3d185731c06370e13092ea9b4702dc6d14d859bf23614a9f8dc29b971ce42c2819b1b9536460048e8d016e36426e5c5690e7200249b58eda9b1700247468d912a7e372a4afce531c3e362a2b9cef3032a3bcca568ddb2a5a06bc76a895e848f39042b982471c0d52b677994ad1d9615a42c985970e7254ec0d78ed52c162bf4157847d1b5b48f46f34afd95fa36b26f3c009008257ec6fd40a59bce02946fc4ef3a9663bcca5687a32979003e76580091bf237dc0078d84a97b376caa296511bb654b419254b38ad252ca765c009080e102476554b3833206c48234ef3a95a15a439c8ef3296600241d89547295d52ce77985690332411a779c577295938d6ab095749b1300240328ef31bf237dc007c00f1a9d35560048d551c6e38d40078d88a95f002476b8ecd1b46003c6b454ad8b0a06bc2c28569295306c4a1cc0091db610240048edb1da636a40078d6ca5d300241d894ac9d5300247548d932a7e37326dec76f2019257e15780090b26165476b8dd91c3a39c46de840904920cac07f87eb12be567c26a95e91d85379e0a7814d1bcd39062b98e409b5b37e40a18daca47b01440278db0a46b036c8df522786ea0db45e451cf8fd613328dfc46b28711a8e90c856b24391a7634e86a2a1ef1d6c13986a50c853c7678e90b29fe343dc7f8517d8d3e210a2e9c6d30ba6081a8bdc40f081a48d2019c033015543ae51396a09f433f948df847e9f2f3e5c7d0507f978a0dec6384fe3829205347f14ff1a1d63fc47c79049229a41fc8775179848a004a868c3711705423e0f190e8a0b71c7c8e744a381ca0be21abc4a306ad0bee17d905b20c20bfc8aa4fed87de53da7b5c679057d1d263a4919b22920adc7d346058c0a3daa7cfd17d22f6423c7cf835322f10bee82d82fd05f6413a630c5d118c13ade7f6814b1d6d3fb686881471fd9043609a8657021a3b227cbc2ab1f2d0ab68aa9185055a3eb27eac65723be117a304c6091fa946d65138e0128c23b24ac4927aa2df289c10f9460a06f48f481b84c5244d411e0048da31bb254fc76b4feba5d20dbc6484fd5a08e3fac0a18fd49feb00f401f8ff4a287450c8da824122dd450e122824f2285529e286850b0119527e2fb83bc88cb0f1c23253c7809e01347be509f86e61c149e3933c9baf462c6eb8faea10342042b5909e9f2f0ac47cb549b8e0a43827fbc7391fee081aa40c21729014e4e2b593929baf0ab48ab4c919922375a9c7d38f2d9d52161c18096a90309cc3318fe5237e190a7d0d4f91f414e3e2b490f9271d51f69a797688103020c040547398a61204649546986e22e5aa31c2c52c59517e169833126515166330934711d93cce2458571115a22ac98e8f329abf1c1c6af53f1a4da49f2980d2f30c2e4c02989d24f2625321e9f88c23092a321a9f8c48b27e1515e2459128a53f4a7c40d545586f60c64b9b487d890221f2a25cebf2ced374e2568dd2a873100436654238bc21d02891c6fb0c0e448aa00cd1b045a2e6a9ebc21b19854f362c586750cb92ebe383870b175d20962c582d3045a0cc41b88824970b1c2c6fa43ed99d24cfc5c242318e3a5a54adc83ed04614f2e2f08044a6770f74482933b1205417e381905ea7870dcc5a153bf884e10945db53bd8e060dbcb8f9265121d152e2c5854aa7770dbc36453a389061a423d0c7a12fd14e6e34888a2a2175d94b4945ffa76a4f2a1f3c68507ce17fc8855385821e0eb2879c26b06da43ca9c1c155294d4dee25487e48a0b4ef42825375856e4e123f2c75305aa1bdc3f253738cee40129b6c83f1ed94d7ebd28ca4a6af0db4230534d8bc20ef29a1c6fb0e7d4d06944836d2d125bda99dd379111a5a1497653298e1608b41b8934d25d94c8619897b6a63f212c663531588525db243cc40f10f14c363429612a60f1b6c3a15305aa2610e296bce7f113e0f1c01b4d6b8de235aa95ec911121e5b047315265895249922e3c3dd0b8d4ad696e96248bfb19f42fe9056a56335e459852af8952518a942c6f1268118d63778634a4f71c4437d94c4a4cb1bdc825525186620b4c1b89624a4831c2c16c93c099d71c0c675522f86c6500212bca6b23d9082e10582568c5f18bc31b86a8a28b1b4436c8740a2675f3cb994feb8c12411c7f550d98b7603547c750838132036c8a29013090256a23ebc00907621f5a294c5290a593d9e89990d89e3b4ca484146059e3a15ac7b346038c0a180c046520592461d1a8ffc09301323bc28efc62f0c6e1ab27ecc14302923f628ebc7790f4947063249372a37b3f9482b51818c6218e435640a78eb214842ad80a70c85452ebe29192820f505c08394eea28b035489ed01329ca5052899d1e70716470288fc2fd1ce54466326969ca1db0f4c1e8808b2b29435e07f959ea1a712b421394e0844349ec11050c98e561c843744df19be25df285ec7b30cc142de5c5877c9923073464850af85c21c548d950998de21bbc58849578e2a255a83ac405245d41b65c5878096171bbc37686f1161541a663e8cb51702) (ReplayFast.packedGroup 6 0x3546e04283859a393a007c141001d0036337800c848f196437042178e062eba0e4d2fd17aa4d6a0c7c04d228d05fe24e82c082e3192c92e40c980760322099c14d1359045601e9152820b00fc7dc40bd88b202f2060c75b1ead0296299817e80734dfc38c400f84864102006c36d25b500263798fc0800f030400380a5022a04cc0c5800d0072003c02d805500ee001c08280088267003447a8006822b00340048039001e016c02a8077000e0634082d3551bb23b0c6be8ecd09aa0d4a060c0390036003c03b8007014715f49aa400d800e003405140398182003c00380090886069c3eb81050b2202942ed81e903a2085c29f855d00720dd494a89e513890296052857f000d030600483b10506003c02b805b0886183c08240a5800e1b5c31993e50072074441d400f814a003c74940a5801e001c051c1a729d501965878aef07762cd2007c007034a063c0d086d70dba073c0e58da6801b06a4003c00d0146029400380650e6e003cb8294db00b2015c2c8955b2aae249c4a584e91d2d003e0068e93001e00340e4400f814a028caad800d2aae001c032873700120ec431e862b0b26165caa3800f036e06f4558957f1c3a3adc71c82af1ca1003e00780a3001a556c31e88ce801f085c00680c10a7e003c2cb859512720034052811503c604cc6f5411581760452060c0070af60192052c0a3001a556ca3b80070e7a1cec319862b0d52370c051c00700ca003439d957c80cb003474d400f8b2e165429f8939036500362c98595000e006c60280a30e6e102c052873b00ca06ac0068287001e06540048dfb1d9a39c482e8d691bb2052c224849e80cb003c2c98595000e006c60280a5001a0a1c004804101461cec39b80c1042e37ec70e8eb71dbe01947dc868b00661e92060c0a50146001c39b873b001e164c2ca801b180a00341438569001201041d88dfb1d9a3adc82e87fa814b001c051873b001e5432051cee1001f06bc007401b8a120302007c00f000e1b5c367801b0e821604051855d0ae5028e00d80a30dae1b3c0078741000e1604060876f00721e940ce81b102e206c40ce80a482e3556c88183751b2638ac7068dcd11023992052c9a30dae1b740f181e51b4d028e00386d70d9e006c00787410b0200241d886330c7618ac356819d2f5a028c31e86e50f160d7c2b28e4b218e4052051c62b0c66003c35680070dae1b3c00d8de50e81003e00387370146067400740a38c66164431585932ab6097c35797de801f006c00387370146164c2ca800f0182301400680091bfe3b4c7108da91bba39d412489c12b39028e00d80070e6e540200dc19d0035028606087708037001c39e86e30e76164c2ca800f018230146da81b1064a179c23e8009008237fc7698da91bba35b40a29152801f15d4003c01b1d26003c0cb80068037003c0ca8006801f006ca98800f0142376ca968007033651da050c01b000e0674a98401b800e003c6ed80a1014654b4aab89450035028e00380a1033a00241d88ecb0506028a003c0071d26003c12380072a6202941468170848f003cabe800f1bb618f4315952d053a001ca9881ab208d00362f387cc800f001c00681c9835a53aa006c1af000f001c007957d0d9e1b5c00787431bb61a9c161952d2aae178405082171d8e16442c98b2916562c245968b2f0de61682003c6cf0dae003c3a1876f1bb6028400483b10c7618ac80685150362117ca9680070d4e29ec3c58559001a284c0e48df72a064e3a0e4c0652a8251ecab8400d801e00245338ea9071636c2003c00f014a00243558247001a284c0e48df725d2001a0e4c00907622524aa095711aaa54e4ace87df0f96557a006c00f14ce257c3558ecb00120ec40e4838f1b1a39bca9c84c5001929ee35387a49293091c765800907625504ab8800d098a354c4a4400f801e0564b1a800f14f6353ca988ed515fa05c60048dfb1d9a37640b88d689a9f29ec6d781af001d29ee53d8d811bf529ee765953b01420024020859100ca353c39c8d812a623b5c70e8edf029a092c2cf8a7b2bf536060d6800e9aab386c2b58e169a9f003c0d68ee08dc700241d886d70dc61b742c886cf04ba44e2653c3830acd257e4af800894cf3614004400f814200241d88ecb001e0a0ca988a67014752bc00485910bb6028c07b8da31dad299e823800f801e028400483b10c7618ac0cd845f042e11da2b9c009076218ec3158dbc801f003c763800f2a2e1ce42b98261014200241d8863b0c560a1c3b7900d0362179c23e8a13194e05545098e350b26165453384f10ab60fea533cecb001201041d8841f1b6a4e1c5334ca7850e1ce42f3847d1d9638d40048041055e48f4533c7b9271a0024aae956d1ba9284eabc8d4e801f362c50987390ae63b2c71a800900820a1c0d88d89001e179c6aa847d194d284ea548d8a8ae75f940d885728d57019435545738c7a18aca9d829c820b00242c889cb14260eec52640a18dae1b3c08287431bb61e8c6c080a12c6a028436786d7020a1d0c3d18ddb0ae615a4a9694771bb6544405180f71b2102860828ddb0ae654b4a3b81051bb654b46e3863d0ae61b3c36b87430f4636040528ecb0ad218ac2c98597035a3b5409282af01ee55f4050957f082e1f346f38dcb14ce3a140f787f727b636b4acf823f1c35371e2b986cf0dae04143a18577036d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32d22dac3a50a5e14e429d85b51732153c5b986771036229c9be8b6315a21794a7992ff0a9a2e322f2d5a7169d16d629d8539074a16d42a784ab0e0a0dccb918c2d0cf21c1481445b5874a0c24297853b164a1e8c38296cd05a60dcc382891312224de49e283db0c1e088c1198d18894b1c1433c89ac87db0dbc9e143a58a7212941d283ed17d230fc328893688fb11f45e443ed861212941d283ed0cb21e8c29c854d29ce085e5698e692582085c62643a587da14e4252854f0b6a0e9459445b586120fb432c87a329ce17921f6c539094a14bc1f6852f094a14e418485b50dde507432c87a30a9e1534a738a6517164dcc4fb45e58a9a17921f6d67907d9129618487a30a9e14bc29c8179094a3ba488083690da60b4436d84e91b4a1cfc52c832f0bc22c2c2a685eb20da2e2c48787b1129a284c254941e929b3efc61945eb9736325c68d932919d1129618481790f46153c0fd852f0a76293c29c8ee90cb209cc1b0910106d21b4c16886db09d2369439f8a59065e178458582070536001c2a68421094a5e442f58b55184230c44a68c38894b27e425589e5094927e65c1935119b127de5de8a4116890fb662b8cc317360fb460143a5a64a0e924f2cf2313d6228c69b9719175917ae97e906c8bcb2e2c9254247848e52c2252cb6518da129457843098aa20c22272ca67197d0fb632886ef04d617921f2c34d009a43ca184c52f0a760fb418483e51a42300468e8cc109ca153467344e586de1c0c97d890f24ca2c921f2c30907da14e429d83e51a8a31bc66d8c1b06de13942a68cfe89cb19e497f43e58bd60c241f6853b0a7215a427289e5244e0f942a68c4a93cb14ec29c83ed061217ac27289e506da27024f2d05f0a9a2fd2272c66b0a9a13922f5c30907da14ec29c8c1f19be31cc5a095a72d9621022f3cc4b182a30b22c0c68523950c261f6852f0a7614e41848d2118aa1604b3a8b988b0334749a28913116e2ff42a78c9486130fb429d8539061231bc66d9675095635145d8870506e6168c655867925fe33fc99e8911278a2cf41ed8e0504464ccc69f4309acea0c221f2cc1507c9139661e8d9b19690c2629d853907da14bc52784e50b0212ac2b4830916c60dcc2d183e518962d8c9a28911278a1c143898aef1c0a37d4635865f18c90f96335912f0c4a0f92184c53b0a720fb427289e50b010aee162822d0bd60c24afe82ba8b0319ac61e8b81084a44bc65a934512224f1448988b70c962ff4b0b8c7d0bc20fc466b8e05161d139666f8c730a9e3c8c657858111450fb6297853909ca0fb468f8c530ca2179c45c8bfe8bcf14bc65f86ef0a72314c5209675172d0fb6272852f07da179c2a68a670cd627dc52397071206221453986bf0e0659544fc4a738cd64012523c66b13ee5c1c47e92531eea2faa2f3cc0314e629dc1a643edacea13941f645b596f22ab45ef43ed8a5e14e452385e70dde0fb46d08b5887db1bbc998890511fa22dc92983ed06ea16d46a68b951cd616b4b378b6a87db19ac1ba83ed0e064be22f3cb79268a243c3d885e6948f315c66186ef1cd6153c64b44e58a7213945238baf17aa30ecbc0854d18912f563288bd50a9a1944bc088b917e52f5645c8be4975f307466e8c710dde19442228b3b91fa4a24558d5a7167d291e272853915622cec5239781201615345b0c9c9069a2eea59dc1c915612bf60a295fa9563139429c8afd09ca4b0455844e5acea15dc272465f8df617dc32f91c694f72ab45f244e594f614e459d8baf25822d842728aec85bb0b74bb64baf96fe30ec52086f116192cee63892c119b92ca65aa8aad17712bf64f689e9069a2f22558cbe9147e290c1a64a7b8a7229ec3778ab12f0207246d0854d16ad2ac629c8a7b0dde2ac45b28371058a19bca1685e108720cbc6588af0956314e49608a7b94f65f5c2a78b67184229043788af294f730fc2a78c7f1cd61bc45884937970624dc5884a67943228541a68bde94cb2dac6408d41179d291e5dc89bf13860d32515c6fb1675284e62097a519c527e6523834c93ef1ad4377900517bd129616992b5094927064e08f2293cb3c8c1ba89c1914a2454bbe49ad86fa40a24c9c64b0c9e333a4afc2c51a391a761628caa8b8f1c1c2e34007800e1a724a5c00722f9252600390f6924f001c9c140a7800e029a47ac0072191230600392229163001c78c4879800e36da421c00729dd041e00381069077001c42147fb800e424a140c00705011f86003935c8faf001c75647cd800e29923d0c007221109ee003827a861f001c1874797800e3e4a3b7c0072c8d1c6600391c88dd3001c95546e5800e22c2371c0071b551b860038e448227001c089430b800e0c2a36ec0070fc11b5e00394a48d9f001c9e946ab800e5352353c0072955190e00390f08c7b001c959463b800e190a319c0070dd118ae40d92831e2d0f96162867909564d2c489890f25aa22dc98e83e52732145c30b961710f25a4a307c8c1045a178451592de8bcf5c1ca3686ef160d176eb9097688b4323f492992891325165e55697928b2b196413980c080f300c403c4593979e27e44fb834c8b2355ec4414581916e2ff22b9c0071e8114267198bcc89d31b4c983449f882e3bfa23ecc132f4a2fa222bd31920b5110e33c94548817115422b40a58eb20292192c7970f410b0605890d8855f) (ReplayFast.packedGroup 6 0x153428c855708c6189c3eb836f2efa243c98e884b1932206c662484b90961be4323858906de5df4487931d10ea31e47918c2710ff14f494d487586de5df471e891290970dbcbbe890f0f62212cb83836f2efa191c2c489131c7a327a425c6ed0de6332a313c54d0aae158428c84631a1234141b7977d121e1ec43138d0b0dda5c1a313c54d0aae1464684836f2efa244c2b084631a0a243c93686f906de2c7493e82670c4a0d9c3318cb924e258846274463ae02189c6468d0906de5df4489890f24da2c74529927d1a16189423193a3189d189e31387d7993a21d466446278c4e18c616a84428c4f2be4213836f0c4e2cbcbc88b088c4f118c58489c115d114662b1854d1662155c2b08d0d1942569c42088a51036333226fc75325cd0d9606b80e508e50c6e40d88a51e660e348b1409f813e0d943ba831a84635a5402d823086370aec04f831b2d4e2d6a18dc2bb0c2a1c0c0bf837525f6243c488866b013e09ccba383650e061d3c28c84a909be37d4bc186270c420c6c29d912f189d189e3ba8c588a331c0c3a78c3518662b8c29d84ad1bea0c6c61b44df8eea2ba215dc6630a32027c0bf837506ca19ac30a912f085210ac3128627095a1c0c97d8911111a0d149a982bb2516137c4df89c316aa03fc16289a504525db215dc66b0c2a44bc21080530c7a4d4c335912f0c42189c0b28c150e064bec48893c50c720d7416886310d0a0aec5aa8ae31c0a30e215dc66b225e185c60a8627095a1c0c97d89170f6a24449e28913116e4b5427c884b22524af40f6849b057518c65708e6318410aee4958ac715d60aecb0b4519813e0b5c30a870302fe0dd497d8911111a4f14345836518664a2c89483d513ca4d4c0bc8b59293a1464318868518a238145734631939e1f5a28cc63113fa0794b0042d7ae8e14d43188a0e82ff027c1b283750c2a263c1a289e11eee314c9568c5b0e061e0448a87b3121e4c74488888d095a146460a8517187610ac27c929525c24a2c2b681ed01fe10040b584a110fe1fd204fc09f06ea185438182d7225a2bb497d8913121e22dc98e86f902fe484457388d90c2e585a0bfc2d70c2a0dd48968aed0df21c0c97d890f263a2444446891325aa19ac495892f06ce4844571877515ce2ba446c8429252a07ac894928b0c4a1a3c15e82450b8a05fa16bcec50c29027e30a8ad50df2027c5df853b2535027e37c87032d9a2444487888d263a4a6c4c3898b0e061d3c29a8bb9177a12a437b92e12732186c28b809f01fe0b5c98a46158ee6185462548478aa220521d3c7150f46227c8d98a59074e58ca3b9c7730eba211a3b9c8150aa231343b98ae4902b271c40a8c4c938f18544238ae50c2a312c3b9c3610de23ba49a9836916ae5de433c933f1892568c48886590586207cb3995dc8c2b2b944e38bbb0ee631343228614938f272c7bb96a718822d5c3b98371189a4624618484b89564c4a40ac84b18861dcc6258ae5189219bc16286f112ca159464347738f261dca322c345108e1914624911b148e311c626870107b22b92322c6f9058a19146268793015629948174645858a1c5437c881518861e7c5398645229d205617b86f91392271c53b8617242230c462084ab102929de1b682c50cde09aca1d839703da0e4c0a5877f11b6585c34a825109364b34221883305aa0cf2539c6f90cde0db4135943b0efe0e4c46d832f2846585a523c79d0ee5211e5dd89c71896211c622864d1172313473687730f323122425c7990ee5211e625884717761c5437d884b058a312460b8ae5189a0f643808abb188d212e523836d10962996197919115c9291e2f08601189216b446e8a13a4da1ec489f8f6c90971bec13589a71096313445c86491892284c7098ae4942719e441f937d25aa245c99a82bd1b8a311a425cc1701563122423cbbb04d627244e38b5705b24dbc41f937d25124b5445b8917108e284c622933f189a305c62482c50cde19247fe884b28c643cc2d68695066a052c06b889294272d5caeb8bba8ee71594611855d18821dcc04b96a9182e0e0c5ab8c451776575c625898f04d616249b7883f158219341b38c4a8ee715946118551188615746208427138e31246438ed12d222eec5b093b1189619141b3877291d31e4c9f4461596ae30c41bc8aad18961be45729189242231022e5c3dd0b161d4c256842711d2172ca65887126ea18524fcc58b0e0e4abc47849f79f7a145a359c6490d652796a398495091630924d6c3232921253634f863a911f0b5437893f528d909d613a8f6287bf036c23583de88d311a42ba83088b43223c6af44698b421e8c2344937a4d246ca2f5c3dd207d16862ba87a3074a5aa43d183a50a5e14e438a8a59161617ac49b85a1187e3e443dbc54d196d16862d082df06c24404949816506d24f7445287b68b432c2c2d04937998632f461986710e02194493045eb8e2a296458585390bd659d42d092c115e22f2463382d5244e5c322d0c5a10ec517ae38a8a59161614bc29c96750bd6315c5939357180517ae2f5860faf3a1d8a2f5c53117f60dd4a0345e58cb218f21d2c551074916d632c86a8874b14ec1d285b519be2d0437b852f1a4212ac29c8c73149e0c242f288a11e4517963d18b41176a4fcc6a1871114b2153469e8b851a0516d61d2853b0b6a2e042978cc10a9e31f42d194210a9a)) (q (ReplayFast.packedGroup 6 0x452418b8342802f403c2bc90cd02ca031472c812703ce0da406587f727b6005c12940cba01e03ec2bc90cd028a026406b81ef0bf21f4c3f980cb02d605b411287e70fb656dc4289656844b09ac33d8165018a15e409381e706d203ec8668145007a026406b804d2452094c16c911d11ee1f7c11292f12a32205a112c4d508ce089411492cd00320ff41eb839d07e646a22fcc579219a403c0a2801d0fba1fa4adb96572452094c27c833109aa0bdc8db918309470584a89851284df1354403801d007e09bc3ff834909f620f48db888d231e136c1ff91a4879b0bfc129425982b2020c1a14253827e50620c7c7f10ace145480940a19376460a041c0a114ca020c0ee90968143288c041c083003a521c00d91928107020c19780a120b215e484740a1810646dc0a780a1087e08f40278579219a094c9c689431e7e09643f5818f2371096604180ff065e39cc17f8e892291094e0418579219a03fc027814f047a1f9c88f8e7323360bfc0f291491f4e096412980d72376444c208803f0f71063e22c91b109464692050c18f014246e20c7ca471e7e15e4866823d03c246c482c8a1f1c8d02862bc90cd148e3cfc041814b031e0cbc1e680a1211e41621e6cfa709e6433454a81af201e0f34233943f232a12448d843cd847a46c408a840f234a46ec1e685f91d91291e0418579219a29dc8dc418f831e15e4866418f94e6425c8d48083065e08f40f48ac11e7e063c7d391b10802391c5239058831f052c8d88401031d29de0f48a76958346e40f4808314ef0cbc0d88a9494e729cc0e290cc94e707740f48a6581060cbc8744a4783be43a2495c01b152909960ed8fa68107020c0e1c1c3237109760c990968107460c2bc90cd04ca46ec79f808303c6077482c909704ba028611e8e472361020e041808b010e3ad48cd8a471f4e02840f0905884bb103c8d840a18106022c0438eb504ca097488991490af2433479f919b148e3e9c06e91bb027e02848db95930fd624ac0ed90968143022c00e80a12295298e0d791b8948f0adc8a44a239446425a2bcd193035246e20eac3752cf100768dc801d148e43320e1c1b12325007600e90590ad2070c0e9909703aa403c0a28579036254f479f4579803a41640e181df2295075600e90590386077c0d7914a8387075484b81c3236206b42ba8f3f26c646da0e1cfa703aa425c06b81e90a7215a480781c3028a07bc3fb93b9282a46c49ec95d30aea5dba0eac01d20b206740ea914a803b46c400e91b9035a3cfc00e8579219a039409f856903de1fdc3fc93db271a298cad680b5234a10fcae991a92372065c2ba909721ae46da531d1b90126065c84b401d8af2433407291b9027e15a472e8e59201e03e400e8f3f03de4b0c3fb87f927b64e343ed95352ad6004425482f70e160b4c37b87c311060e9427b956d099500768dc801d0aea46da00ec579219a46e42b4801d0336425a00ec4f7201e03e407295b50fee38b496193b909aa135cbb7801d235115e62bc91b8948f06a48c9401dab0a46747d38ca90039288e0c891b8944352e48894a1f881a100420391b72352469423d84e32339040e0819416824303e419582ef024128761328eb0939747647a391d3274a3eaa232c46506c205e4a4e4773a64640ea10ec46504e60d84467821d018614e43b996272b2e11723b9c9a503f20d8413988cf27123c0a232c46502fb0b9c0be910088cb030c1b08273285e287c97b88cf1e06096c332846522021b6c16f87730d3e5e12232c0c306c209cca178a1f25ee05f40c08465006d1dce50f93ed059e049407994f103660f1c8ed43a78e0a4dda10bc3a70ee624a438a86db134a227cae98e4d0aa21534a5882169253194c300889f0df626943d18a592f0a58cc49480291dfa25da3b9c5510a9a2694960877318ce1d842a788fd28fa30ba1d3c5510dde1d342a689a50f4607ec674974f18ae2c9c3288445120a240c47e8d6f110a4a24ad38c031396346c9f9963d17360b441d38d150776367c9cb49cb8dde315c328844512062214593874d0cfa39341198adb079a4b2468a83bb170a4a642688b9b09ee045c32c836105be2434b9449c98ca22c2c22249c794c629a450d96fd2669270e54e8a3d14e227ac4f349bf93de291453c89eb1545269606189a50c021e8c29c93a6934b1e8c871498b81ca59f24c3c01b17e1005e04c80f90fee1fe49ed87ef0fb6238c0b58011002e24be385937a925703fc1818128831f024402680dd0076063cafd48fb9f3a0bfc7bf48d38c86505a43ac4250d1a099cb10484b86ce4a5a3ebc36d11a516de3c9927e830716dc5f081832d2233320c1c5b717c2288c3eb8cb91eee060a3ebc7d70307332c31a85b717c219e40c182732bfe2dec38292608faf16dc5f08b090cf2060c50e8a212d4e2dec382837d25f2244c488890f278a4c74b628c35084a5f247b4851b04521b0c25884b30cba09b4bb64683a3ae5d522dbc5b71611172e38385ca8b6f16dc341927f19951a0e0c1899a8b6f060c2db8ccd0d0622e466546838f3a16dc666836f199209ac93e937d122e5df22dbc5b705aa060c6658fc728d516de16a875303061e4c2b2910518f230d47b6867b04d6108c41f9649119a331c2c4911b0d06331466496ab0b6d189e13588fb0d6e1aec560936c8b6f2dec2db931e83130624a2544638ac2) (q (ReplayFast.packedGroup 6 0x2a742a997571419150e9b38911111a19c402d805509f2357c5069733084210dc8978a7086530ca42bd879f0f46150c55c86a30a8e29b2351d367121e1d7c51b45438a86151c53886710e021a8c4f3931714791a8e351942514191a8e51e84ab28664d9a2efc1b7052606d22a1d367121e1ec4a3685df0ffa150c4a081c9284a24c22efd367121e1ec4a3686490d461e6c2a085df039225023fed46d12691e6ea36893e8d474d9c48787b128da1924489882907ba24b42efc931127638ec95489408af71e6c35143298f460ca43cd879f0af6177c5018aaf0a8615245348a512f0228ba2efc05b00b21c442ef85dd0d0a17845038a0d06ea16b4981977c8af7016c02c8a11156a1a149b4432986521e7c3d18aaf155219243fe8a2e865315ec38b805b00b21e7c3d187110bba17842fb87390d460ca440383751e2e244c48788b70f6216b43b08a98900f2ae454e898106e6191c38282c51d710ca602d805900ae4c6419483690dce0b7c78b84f51226243c45b926d100e26c4ad3895a900f16b452b89a91476254a3fece3b0a8e29a23e8c1831aca2a0a3b4ce4d155d1c7e43f948c8d77295c27c8a368d47086c52245f980b6016433e942684b31a2c0388075058a09622e5cf850ec916ee328974b0ed115e6336972e892f1c3c3c993b2890f06e4b8e81bc87ff5d043b143f78dde4edc481888527fa22341f9d65925c10f5e7fe83930d76285c42443cd8cca09c431d439d8c961254195d10b2b4d0b0637b968a856b194433b874d1f7e241447e882924a625fc78b877d056a1af4b7542bd8b5e18ca137cadd15a22c6458097c31671099613585ca84bb194cbc24229895610947f941c39146244c6bb85168357109c256976913ee229c35d939c832b0934128869282ef1c7c1fb879682831a8c87241299146244c93c40438ca2010a084c4150aea519a065c0cb1f6a06a47e740cb9f6a3e3c08480cb04b904262dd80e3051a005a065c0571efe03e401e813f02120bdc077812901961faa084c1091f5601cc03a8342825b1fcc0b740cb80ae3dfc09e81091f56016c7e280591f3a009c8bc8fd101961cf411f8fcd1f2a131413740cb80b23e7402d8fc500ae3dfc09e91791fa204247d584f3259a100c065410980b2015c7bf88fb02ee04b408481c31ef504260d58ef1007605dc02d8fc5005209941608109080a0ffc7e88fc328a608a47ca410982ee016402b8f9d1efe050408480ff1f0606547da426583463f3a0d5c1ab1f6904b61328f95025a0a4c7da412d804e09947ca817700b2015c47d8f9d04863dfc0a0805b1f8a13cc778803b2e0a3dec09687eb1f6a0a1c00b80df244a004c1ff8fd104df430c7e1426585de3dec7da81af1f9d05de0bb80571efe016c7e284d71f9a1354197807300ee144cb82857d1ef63e3c17795051f2a0a1c7da417784ca015c7bf80591f3a05dc419800e82ef016c7e28fc90802016402b88fb12363dfc26b8fcd1f3a090c0a084f3030e4b347c7857d12ea123424e849712da25f40bb896884cb3f2402d8fc500ae016419783231efe3e741218141001e20cc48c818703a23e3a114c05900ae3dfc47d822904bb5c147bd4259859e005a114c2ef03874fec096410984860bfc6c140cb8e7a3f32050c39f0082014c125806d108a5d7c24a810481070144818401d890e4b3200bd1b10386020c9c680a1236e007482c80171f4e15e486680cb212e465c9c984d509ae56148d440cb802e0992041c01d20b215e486687e70106032c471922904ba403a065c01d20b2020c05091b7002e3e9c26b91a908f6395a041c0830af2005c7d381e521d1020e2bc90cd1e7e03743f387f9003a416409f80171f4e020c0f781db03ca425c8cd825301260bdc1b59131021102862bc90cd003a416409f80171f4e032c8dc81db03ca425c8cd80ff01421f9c09481c31e7e024c8a5836b035e042644c85f90fe502868dc8109035a04249c680171f4e15e486691b103ca466c0ed8e5f232e0e2c05041098fe21f6c9c6801d20b2005c7d38579219a46c40ed909701fe13dc80795b711ee1bdc0e18f3f0126485c53a902d02d9032e8d8801d20b215e486680e5027e013c00b8fa70106076c0f28a1f212e466cada838b2b221ff48c182f706061cf48a491bb09a6288200ec01703c23e9a00bc017212e077400b90970af243344a8914a802f096433d801d0af2433411480cb20b204240c780ff06d2005c04c80d7010644c48c1826f202605ac135832b102e0af417f8243105a569c42088a510365da45bb432b84d64c74936881b26de569c564426f8af2433409f80830fe61fd43f887e90ff248a41e681ef22924b3c77180312226583419584fb236d096600e8579219a08a406590590212063c07f813f06d2005c04c80d7009a50a4a0a8479227a12b43e987d127721c2c3f487f10fee05ac0f78259223a0b648c183cd066a45241378ee32225063e09f80d705ee0e1412984790fce119c0c741098af2032c82c80ff219a04fc1148369002e026406b84d50ac648a4716942928861f9c3f8816b068a0e1c1eb8109084e19ec2bc90cd1cbe0fcc1ce86dd12550fce4388877263a49b48b1881b2b4e2c421ebc579002e505c5318a94873b46dc45f856b2e2d08a600b8165018a15e47eb42258036144a00bc01720b2032e0f185790106466c87482b702aa) (ReplayFast.packedGroup 6 0x89c54d873d24390e0e02c916500b608b43b442b386e20db44c296a7137101d61b8837500ea2b12147c05b0576007402a80cb03560adc2a141aba43211ac90a40718b12137a00ec3f5003a01c48968a0c80e30aec2a1828f003a01c438b912d155e08b403ad6a9130101c68968ac4803b016c72683f50576007433f85630aba5aa41c18adb00e225b44c895d7140101c62a180710a6208b44b3407180e2162432687612bae241471e897280e301cc038807500ee29340d58a60803b0fd41478a110576150c02a805b03a245347c381dd1c9a2ad449080cb0096015c11382b3045a0f2c8389233215a04fc1299591003a1faa1e5c05b1c9a2ad4339805501960164235846d07961b1450292448a870154065805b00b245ac235916c87eb0aec147805500b65ccc21b91330bc2180445d8565137d0f2e23585c522d90ca68ec846b23a90a3e3bd82bb065244144d285430ef62694147432980b639341b482bb00aa0ca489997330bc2180421b912d13860f2c4ee89cf138a19c4bbf43cb938e4bf49609367145d0ca63bd8329079644b42a143cb86523d74506854d0652016c7268f5d128e279c1b485470cee29c48148a3c8653016c72683690d66243c3d8931d057601cc038802900ea01dc19483f50ec20f2c44f8a611402206c51443f58a9a016c72683690d66243c3d8802900ee14bc1e5889f0ec248e452693af152d0ca615d877b0eba1a8c02a80cb00b600a403b856703ba135429f83cb216a48e4921835324550aee039807100b600a403a807706520aec3ae83f50f4a39342c383690d460a3c356871b0d66243c1e587b1113e1d845308bc313ad1c6e02d80552e661584210871b14d2273c38fd3a112811c6e38d978f0a2d1c6e35f84ad0f024bf440a46ad94f228244f7428f83a21a8c1b4805b1c9a195c45d856703ba030c147889f08be1084356864d0ec223f492986b314f2284471d8a448d5b01cc038807500ee2a8c530979114510a3e0398071004a00a403b828f079e01ec37d820f024a06cc1438361130e1ab419786670e364d2c487931d0f621b1c9db8a1a8e37258cbdc89b88d674d9c78b8a028d474aa41b4805b1c9a00a403b83cb113e1a8c2ad85570e361acc5018a51145e277460c8a968e37284452e8a4513de306455146b3a6ce501c48a8a2913ae280485e8a4c8d472a4c53f818322321bbc99b458786520aec1fa875d0f4a161c35193b714891a8e47e92891dd226e4ad389628b0f016c726858711fa494c94493672f324cfc4bd85310e2a0b7c48045878eca4edc3b18ee90c221ad4802899489f71bbc246c4ab13ed0fd62ae87990f160aec194807300ea158c1fa848d05ee0d0a246c32905761e2c3cc856307ea1cbc2b287870e2e01c403b848d140e25b44fd8a0313ea192490286cf0b161c1c2568935250a2642246c32905761e2c3cc856307ea1cbc19787870e2e01c402d805700ee123452f8a6d12e629a452485871ac6481436783dd1282267483780ef111d123638b848d1552294435986f1129d1236197807100ee123452b896f240a1b3c49f92e5133112362c5807100ee1c1c256848d150625d432492050d9e2514942899e891b0f743838673084e012c9ea9769207e228c45284fd09f620a49bc890708de23c43b0848b091a091448e941087eb159498c83f512fa25bc4b689730aa712b49d543f58aca1c5c02c805720a60fd450389fb140627d4384893528da1bc41698dd287eb154c2c383f514ae122c525458794be122c53645539552122c53f43f58fa20f74385848b0d7640fa18dca7906f626720bbc0230052248c0bb42bb8aa60fd43c982bb0df221fc1948029004e008c012831b2f8e1be494d89e1157a2a0c01480770a6a1db45368a37079624948708a990e02527c634431b957a156c536831b13c228dc2bdc37523550c6e02a805b13fa14f450789530c6226a215dc3290f260aec37c857b13fe0c6c241887f13a515ee549866b0ab6297c1b3927113a61094897856114950c6e54989ff06ce19ac93889d30846198c908818314be3c6c094869114f90aee3c986a30df20aec43f831a85770aec2ad86f914f2158452e857b10fe27ba2bdd4712f690c6e15d86f906ce48442bd85610636109450d912914910c6e335831b1226070cb788a488637192c02d805510d622dc227972d01620b0c7d042bb8df21e5415d8a11137a19ac90889f313f61e1479184252736280215dc79506521c7c15d866d0df248442b3831b138a273cb63878286371be494d921106ce198c3a7866d0c96108c3cd8587053e3f94133871b0636070c348964926222a5a18dca6906de497a15dc6f900e201d415d864b25360d9c908879b059e0c6a3cdc4230162066c0d3844f2dfe21a41b497268637198c336875529020a7c4ca899d04ce0c6c0b842bb857626342ab96a7138a273ca4d89688e3f1be44f784230cda48445228a7910361e14451869115451a8e3c986f90e3e125435187958df221fa351c9ef0af7158415d43f58aa60ca455c8a8b0af61c5c3c48aaf0aba29c435185650ac6283452d83f509f228f2351c05b00aa122c24a8a0d0f2a279a2bdc3290f49154e194879d0f32150e51e8ac500b6393455787011516150c52d855311762834870855714e1154e02d8e4d155e4d9c489886b0ce21c04014807713ce0f2c98b889f14e2)))) (q (q (ReplayFast.packedGroup 6 0x324c2b08ce50e06164480c442f8e9e10ba1abc36906de3ba45ff402986ce15a434186bb0a7a158438986f91a3e198c3aa80290cbe5a9c591863117fd00a63898d1f192619dc4f281fd18d24d9c3808913122a00a49bc87b309ee13bc2b88717094e1b9c25c84b7164609d437b83570a960b545ff47179a3e324c33b88bf0c6613d45cb82d1024e078c821909e8d8b027c63846bb8ad2154a341c5350aa5187e133861f0c4a4d2cb1089128aa70d9c3318682892f1be490843a78c8604921b1c3a7187e0dd41b1977d0aa62ee424b8c3d074e30fc1b182c50d16244c45b86bb186e570c4268ded1872178495681830af21c5a35dc911278a154c5dc8ae3092e30f41d38c3f2d4e2d547028c390d671c4432f4553874e30fc24b86b31879125e1b18ae328da23f492983a72f2e30fa1d3c3630ac602ac1d38c3d092e0cbc4748bb906c64b9457143a786c6158c6188565184215742a981fc86c730ec1b1867f074e1e64b5543a7874e30e45aa83630d763084362871b8ac6211a362c70906e208b447588c510560f6c57146bb8aca0d8e1d38c3f06c630e433a870106ea4be448787b115c64cbc61e4363987630fc1d38c390e022b8c4c783d906c62ee21d3cc3b074e30fc04b8369223630f472695d3113e30dc3628bb90d762b8a362c3a7290a30fa1d3c6c5177259d488d8c3d1c9a2d541b995d3113e30dc32686ed074d1b1688d86c48d670dbc37c921103fa1acc8d047178e2e027a362cc3d117219243268c370d8a30ea38bc3f118411b1637d86c518721c4455d46c586de4cd4359c90f24da569c57144ef87aa574c9a6889689cb109424a869083fb13940fe84ef198507f63598cbf09ca07f45838cc117be025c60b836919761aee32695be8d6713940fe8a67198113961b386b309ca276466044e58d76139466146bb8eba13ba359c6b308d21dd466046b389ca330c35d8cbf030607f45ef8a1514320d3416286b319811aee2728cc3131e13ba359c66b03fa2f7c1b7853d18665cb446d826b0efd13963568cc103fa2f7c272809706d235e458344e583fa1392356c79322a107f6b3a81fc8ce714f43bc41fd84e61d6c5bc969102f23ba4232817d06c2330c583910106d230cca4e87050da61b6c33c86a319824a6c331853b030619cc4898911105222dc9e28e05197a07f463b8bfd29a632fc1ea91368d471bc4328920a89df13bc47e925325122c1c3398e1317bd19ce1b09353267e2de2277ccc1265e2c1a1d5c8f5082e1cac2e884ef0755180e2068411246108761628016803b007410e4465803a11920c4c01d031109d600e8274848f00741234595803a16522fcc01d294d161e00e92d68a8700743014529803a14a2291c01d2e05137e00e8fee869700741a544c1803a222203ec01d00f902f600e80bc8183007406044bf803a3562250c01d0e65008600e802088db00742604447803a4e52220c01d1f490fd600e8f9a879700743cb4383803a3e2a18dc01d1e790aee00e8d5c8567007479b428f803a3c82052c01d0149096600e8938847f007477b4229803a3b92113c01d26c107f600e8ed8831f0074767417f803a1d1a0bbc01d12ed032e00e8ec081370074470408d803a3afa03bc01d150d01d600e939e80e7007475d4037803a00da02dc01d0119015e02b907a80b31dcc9524057a09215ac83b4055822612fa025c66b1a9500a6943877c804f063c83d4025a2b60bfc8e240238c9e08a200ec2bb003a012c12c80551572352402a8ab9157a01cc012802900ee2a0c011855b109629b40928a3715320f3c01389a30d765b24883853d02fd009e2b080239506015455c8755157a0094011802700525f1c33b805714da159c37c8f7913c228dc98b940b23561c1427b836902ee25f202bc5352ea9015655e80250046009c014805715060154be38f3514da155c52b8eaf122a1ecc02c92a913c101663308a3680ab158455e8a570e06156c02a40578a9a2af452b87030a8e0156536924b146d012e00e82bb009609642b28a0680970aec00e96910096016c02a80cb03561c5c12c8aa91352158c1c28a572f8625f2025d4f306da09644d4401d85760074147804b00b2025c774805500b6026cb9984370636015c4dc86790ac2366c4cc405786de015a02cc04b051e016403a809b86ea284203ac8bb06ea27ba02cc01d012d012e00e8097051e0aec025805780aa016c5089733086e22ec89985e10d022b6c4df404b803a0aec90c805b242a100402a80cb01b601648b2805720d601d4147868b0096026c71f9705205600f409e81fd094246fc43d8241047e4e3400b912b0baa0a247ac41fd80b6485420080550196036c345809b03fa1f4ca0a90a71786487c291871f14d107f602b906b027a00f402c916501061804910409b805201dc48f912b01360f3c909409b80b2459411f803f00b6485402a80cb00ae41ac025839f01365c14815409b8802036c09e8dbb00da46fc37788671e860f8203ac28f003a1a2c15d807300b6016402580250052015402b8077019601d404b884b024a247c1e78ff9044e41ac90c9165242a40ac895921301b6100407c813d03fa08fc1cf87bf00da1ee48df87ab10ce11041dd844701360f8492f8aa2844f01d404b8375056501d603a8a0d00aa016c89980cb2432036c02d921500b2459402b906b070626042fc9319155e) (q (ReplayFast.packedGroup 6 0xa434583670cc614ec0cd81ad2202527491786db05be00dc1b4809f05860a24a3792eb1e12087c13183d32cda13dca4382e31fda1a2c344863d0842070c1b1826d185243e44268b5f23123142136d01b261e2ba20e1c66b0c960d44a5d409f801607540cd922f06d200a429d817d01760d9ca4e910105be1b6c36981a7017e02c4060866b08ca0b5c3318ebd04da027c32582eb043e197ca3a8913122221ac45b93c503860ec4af285e1058a37b20e1c64b08a21134212849503850baea2e820704be521cb36426d85be527401b86e70db61a2c26a826d21da081c17180d105d60fbc6ce42eb8d161a2431e83a905d624cc1a8c483185212544268c9a85d70b147cf918b185243e4426833116bd09b610f865f0bf2158434492f70752078c27a41d5801609cc0be80290d160d9c331875529020a84a3793ed04b6049402d80f302f206ca0e1cb911a0e381458e40c180164fa400594b103aa002c23280c121da00a4345826d0aa61dac0be83670eaa1b6c172945d040e096c12f94810e8a02ec0d39487006e0b8c6488932818300a4345826d0016154c3b581c303aa1194139817d05ae0d9c33195dd121a0a8436d82e5017606b401b946f1e124bac1e982630e8a13dca4382e31922406c0608b3084db4ab400541d580165a9c0ea87510016119435982eb04da0d8c5b28af118da12ac37b925085d7002c23281d50ea2196c29d818316622e9425586f705a60cc45d294b10db60dc432f96251a5909b6014800b06ce4a5c0ea8425092a1a2ca58864b043e09cc0be86630eaa09b4b27844b01620ec4a4082a11fee4fb4167812501e606cc1aa90ce84db21b4472969283ab002c014865b0a76119416b8b2718ae343424a81c317360b4c1988b9b18ae192ca5881d50db65a4c32f88df1a3650049e287090609070eb53800b86ce1ab40e1800b04da14ecbaa854727ad09b60e1800b00521a2c2a9853d0a6a315c6018b27073a3432134c81b2ac615e20e1c00b06ce070c13486ad06ce198c339877518bd09a60e1800b00521a2c2b482690b6e154c29e8af113d227b41b186f705aa569c9728ef50cde0b143eb883d10820cc419c833b03da221445287b316ca206c61785610c8a13e4bc495250ada101cafe42698ad2070c00583670d5a00a434585530a7a2f220e1c00b0052070c17585b7136626dc0b8c64b092a5a4c46e931d058a19bc21281711ed2146c134826d096212ccbb642eb86ce198c3568be91816086c3bb41c3801600a41b391510f3e1ab40e1866f058a09ac0b841c38c9610943a881832d762cc45468a910dee0b54ad392e51dea5ef433782c504d60d443eb883f06720ceca9e93cd2622035c4358893089d002e0148367092e1be48a8879f24e2070c175836f0732129400589c10305002e325866b225e12548d5800a894b0dbc1b1835789560d5a1ccc3670df249c4014866b0c4a1094213809f0f060dbc487926d24fa1584570400ba2c64c3ca01800b1be10d5e792916280172294436814d0822140c0f6851b2c9e002c44a42eb86ce454437c92710f3e00a41ab82eb092a18c458e43578c622b9a175c36f03fa0d9c8a8879f0052192c175912906ae1584325839d2d262bdcb9388da86af0e7458942eb86562c720e1c36722a21be4938879f092e00a40e18bbd17f2192c24a96931c4a236a0e1c36722a21be4938879f00520bac1b18183084a192c24a81c3116e5a4a175c35706ce454437c92710f3e00a42b082ea86af0d9c33191510df249c43cf80290cd6027c2128f23225e228c5f6887509ca2fba175c4ab277e145c452977508e24efc3358bb717a2070c3c2869117a500a61b38775005244b41b38cc90b6e1be4698868324e2342462d82eb2cea12945d042eb9a12316c6988cc9180e323cb1b870308c633b2094d2b92d6500a6896802881832c9c5818af128162c4204ec17904e60302014c3670d5a1aec29e802905d60d8c66e812922c646844528911121e3da49e2926d25a61b0c04e861913261c4c1ab8be524fa2c321abccdd2cea197c5bf8b0d1c0a31a2094c36906de3ba45f2409d99ba28d4518809d0ac231ea04ecf69096612c4212851b0ea219dc09488cd013a09ac134976c85d700a435d853d0ad21a0c1ab82eb1e461642175c35705d600a435d853d06ce22941cc8c7109de458a1ccc8a70f6a228c43585690cc610944f591070776193c60696210bc213dc9f5844b041e09cc058856b0df21c4c14c87450ac20b0c1978feb07310d5e17580290d7614f41b386630d8a10947919107181a228c27c803f2c42340452a82671ba10bae01486bb0a7a0d5c26a82eb1e9a1b121abc6bb0a7a00a41ab84ab0ea2187c6388d011e461c4c45088a726fa1c5c5588c1c8e2f59d4a588bb30cbe2cfc1688c690dee4d2230fc6bb0a7a00a42b486830af618542779163114a16462b093f689df0da41b78ee917890d5e69d8c6323560da41b78ee9181d0bae01486bb0a7a0d9c26a86c51e46229448a82eb2f2e34ea175d1511e46229448a866305d65e5c59f42eb9e46228427c87510dee40b49fe83b1022e3bbc1de8c690e6e1ce417582c0805315a434181fd1a3e1d3c1ab84ef1a2200a467284a90e061e04488890f110a2c8c37b92652f122ffc1d896751dde2e5c4128c6889df15a43418d1f06ae0d9c35d853d18a607f4331861f085e) (ReplayFast.packedGroup 6 0x266c58d409d8086008c39380b30b324bd4011809d0236170c657411b804602cc04e8761016612ac0118f5b114e4df45a084652b4e307a04ec4ab11fa4d3c04e928902321194ad38bda82335ce447e409d9eb62c0a021c09d0046002c02184651839010e2328c1f0c8e010c04e85990166008ca368905116e119499080450cd217845a885310cca030c07e8e3b17b503f68759694808702740218ade813b166405992f5013a19342228fa911fa4a247368ab0815302a4bc4409d801635143238b410046030c059859925ea162404e9425195e38f40058b41107e569a04ecd450c8e0b5455f81690cca12ac2cc85890ea2145469980fd195e159c213881b0cda122c94f84d511462284453934f1c1620a445b88cd103e1ed445584ff0a0211cc2bc92ef04ce02742b880d7058e4b3438640fd85aa0db41358f6d058a1f94bde883f0dfe160442f40b384da010c5f48b1101631bd432682d506da5c3a04ec36b06625a1a021c465004702cc0218be92cea010c1b180b317d202740118b8305a6002c66f864f084a290c37a8331235a49d4482890311fa2424435881f269e1ed4178950701fa083c10984510896103c07080b119ba1a3cbac839a816302c413986590e95010e0ff811b00861094005827306c23c8c1dd88a302ce21acb10811d0cb23512021c1ff02fa0d84139800b0236109404e85e10b32010c16f910102ca0604b0f88a302ce588465786590462217c6a24043842e008c255811b0dea0eec04e81ff0402134408c8fe70016193c21280b30bc216243a88043053232bc0b48bb50d0a0fc416987110bae340c1ea94d9170a1c2c45a8869114220049cb93eb2c3e0e8410880932ed90a6608d81671e45010e01186f5023602740ff82011fce002c6a18ab30085085e255811b00461bd41dd809d03fe0804268836104e6002c21285890ea2178c10b82991ade58849cb865905da3514731890324e90a6637a85990b12241440089c905a62ed210bc09d0bc607fc1b0800b02364f24384816716ea2eccb0f81650b2908061b0827300160eec32784250956178437a85890ea2221c44188851ade21acb10934f12064e5c9f586290cb2587c10780b102ca0a64880949d05a21b6c16f87c3258a176410085e30e122eca100d3311a8507fe08d8023001602cc60f809d136626dc02141678b32229448389c8823702cc04e80231792046c2cf859b001631cc37a84451206207ca15967516c9046e0598bc9013a008c37a811b110a240c0ff864d0429046e37a800b18e6193408d940d0b51046e0058c730c9a0d8425586f509a209cc3ad85e10b12145417684451206398c37f811b0842109c617887918e2178c63686850bae574c8f784690a7d046e0058c730c9a3d2c22240b3813a008c37a811b0b3a059c47e80b303ff002c2228c728167059c47e888310d2027408d859f0046084c2ce803f05aa1bd42cc8425139209b425593eb03fe132c22580e1082205a43dc938d2aba02cc04a944c82d3002c5614167813a046c2cf80230422167401f8599269e08042128217148609b44e48d6b1ed224140b38169096221ac3d6844b08a21f2407080b2842f008c04e811b154a08060058c3f0b3a0d146398f450c4a085a08dc26b023503f607e80fb0a39046e2cc811b09560d8c10088fd0541080608d84ab06c6193c2128a3f148612cc258802305aa1bd42c4875125124cb413696dd088a0d3c4818169103e38bc17a8147023e1f643d382b90f81046e01182d50dea16243a8820102361f0a100c599116a23f410093970543272413642019072085208dc02305aa4a24100811b0691080637f809d0b121d44212864f265a17041008c0d04db002c66f42018c9e1d442c48425265a199c011934f05aa02742f086f50b32272428e8fa9120a240c0b381691ade207c9cb85a905ea0bc45218cd90766051c08f85d90fb2088c10087a682370d1491340438776193c21286f5088a010c48289031ade21ac442939708a236640ff82130126103c07093d0813b046c011809d001601146394217a44e5b7208dc9eb013a008c005804519bd027601186f502360d8c327800b19be11144828d6f0b4e16941078213076e0d8c22289090f6a23f4944890510d6337404e81d52b4e2fa20eac3612bc1027632c8a3f14860b0cad38be904e60d840bc9353013a0a848808b8321a231fc05882d106624a04bd191ad0722121457e411b823627ac638851503aa085c63941d5a25a31c208dc9eb18be046c27c81d5189908560058c7283ab002c639864d1c761584617411b93d6317c4f489ed0956008c37a800b18e61934a6f87612ece33f486f875f1206084c1dc88ad110a15b426780e502361b32011caf103aa008a0ffc4ab077638540a484ca83ab193c58883bb084a25744b085891e4627ac8838c0d1146228445285e1049610444358885120e112c9f58e1501c205243dc880503aa19743468667167e07fc3b08b4083ff0c9432a86a883ab07fc10a402396222bc4598802309ee13e458d871313d61e142f08b3f25822d0437c879d0e7d008e5788b31124a2c0c255859925ea008c6ab81d50bc24b0459f8b410caa1a043ce86a883ab2cc424a8af0838715d41d240c1890223b49a3856c813f12b42a5402983fa3dc465b400b86ce1ab41b386630ef2075405d80b10182002c232817d05ae))) (q (ReplayFast.packedGroup 6 0x13c02e8845008201b411e808f1d1604e46c7815b00be37a442a93db10a63a1c0318d752636107474a8b150496389c70481db1dc6372417b825280c7023c74581391b1e056c42c87c910aa218402081471d06018c07880f6828f16342c5815282730104422805f1bd2023c74588530ff221549ed8861009a36cc027805d0b1e16342c580f90f4e051c0368139021e35d472180911ab603c40a68e61051e3a1c20a8e8302a711ac1f0414d809a36ccab582f70492090c70494131c4d051e02f82051bd104e60268db311c61354ab582f70fc6013c02e806d021e390c09c8e7903b2372447b95b5066615a42518e60827303b40268db32ad60bdc07c911f060639847138eb31dc63a541258e08821f093412781fe811f017c6f488450fc601346d9808f1b1e03e4262952a8217064c6ad408f8082215402f8de9011e3724081c1971d21023e9ed804d1b66013c2c7858d245203fc26b87a71d06023c04c80931aea356c23d80e901a103deac38d5a80bf2154020805e80c7211442e804d1b66013c02e858b0b1210547cc823d00da036c0738d751c8616f40318e9480e7101c7434069812603fc3d3405f809a36cc027858f0b1a07140e78dc91aea03fc034404d80be39f4020858f0b1a3b546c781e103c6075c6ba8e791b92013404c80fb06da5db202fc05f1c86072c0f18de9071a39e2034c0990f4d017e0e5810300be13546f48e871d1615ac20680e51d1604cc6f4405f839637a474381031d1615ac072806900ba163c2c681511b1e00f402f8d75009a01cc07b810b1b920264087407380be35d4026806902a2363c01e81cb1bd23a1c0818e8b0ad6103407280731cc20174a4c805d1a8e42443ff8e950492090c70487e11c4d017e0e58de900e639840ef805e821f1e9cb2d4103839637a40398e611d0e01a46a381570832040c74a84e70d4e04e2081c15701ca01a402e858f0b1a094420781031c12096c02d931b01e235d46ad804d0076173c04881470f4e03dc09c410384a201a401f8147052e05446e48d8f1016063a06bc2891c1101ce0aa90bb00d301cc713815302aa0c4c73c81031cfa01a411e824504823a54721822701da0adc6ba40699daa363c01e80731c4e014406b8e8b05ee01742c7858b045e2044743840d00d21eea081c153021e040c6c7410f81ae3a2c2048153062639e40398e2700ba131408788450fc60adc6ba81d30299054e0398e2701ae3a2c17b858f0b163984121822f101e214c76a8d8f02a639f4100c409021d054e73080731c4e090c17b858f0b1608bc40788051daa363c0c78e0901ae3a2c40988a902a63a5420d85b1218600d41e7418f8b1e1624177821882a7162c2c48251082217ba039c31f1cf20c5c73080d71d160bdc02e858b0b1201cc74a8251082217bc46488a910ae214c41b833d07160e246f48e431daa054c07982551b1e016c1778e090512356c0878e7d08263a0c743805313a9043e2c68589098a0f02039c31f1cf20c5c7308217026e01cc18b8e6106420c7417b805d1a8e163c2c4810f0c6616bc76a8e091b1e0bbc10c8805105e0cf2087c321063a351c368810f0402063c741841715010806743806981ca036c0348de8831f035c745840300a601cc18b8e6100ba351c2c78589031e39f43f08e091daa00fc6c787b905de52520c7c0d71d16100c029805d0b1a1624020806d108a0f042628ed51b1d01ce18b8e6104923824100810f1a8e093472187e11cfa080c2e686d106420c7406b874307563a0c145827b0422063c03984d51b921b8c74383531ae9084613d82bb0759035e6a380d70422389c18b8e6104020944124824d0da2043c74a8e091c864b2410187e10b56527c724421181ae090c12281ff9cc206fe39e8e9481af3b546c7803d02ae0bdc02e858f0b1608447138051045e20343fb81bf1bd2139c0f08d7501ae1ebc1fe85130ad20174b6941bf85ee163c2c582111c4e08bc40780511daa363c01e858d037e372407d81ff0f55084618b831f1cc239e41088de9037e37240ab858d0b160e2472180f304aa3e640e38e831d0e3e346ba42178712390a0a3c4eb1d06014c02e8147080a576a108c31f1cf20c5c1c58e60840b039474342019a8e090c12882491c4e3a54704831d06420af20a6d4511b91051e2c6858b09aa13ac741840507c5019e20c80212186097c01a8205094245fc6bf405f871639e202ec05d1bd204fc6d981451b1e052c0818e6080bb01740df8db3027a062c6c7405d828e37240a68d8f027a36cc0a48e8b01f6017c02e858f0b1a019c46387a703ff0264034c1c71ae9019e39e8e9500d2019c2c585890bdd067e0498181833e356a0b4c09902cf062c6e441479cc2051c6c7814d83463a4208ec8b30509046e1628c9c822f109c25689f681fb358c1b140b38166334a058c4230cda192c41488b7119a25fc154857881530cec0f58394808757ec0a6813f09b9008e0118043134a027601184650046010c393809d166234cc0588c0a813b02742b0811b0b32008c0598043013a1c9c97a811d0cae12ac07e8c1f17ee193422292d9120644549478165110a045c0f480a9018606ca07ec657095616642c480b11a060db43f287070e16030c6a18bb50bf603f208ec59925ea2d0456f8b1b0c9a24f4135836d2f660fda08dc023008602cc04e872709f215846818bf70c9a) (q (ReplayFast.packedGroup 6 0x47dc8f891fd00da419c01d9023027a00f40278e9d003201cc8ad94b92242092c05085b880e704f401e804f048a2c542dc87db01424b44008406fa41247f403690670076408c09e803d0fd6019c8bc886522b6448410182208027069c009406781ca038403990dc80c347f403690670076408c07c813d00c24d5426a812b0fd601bc03393f880df01b4833803b204604f401e804f01361cf400b920901ce103c7b0406780da419c01d9023027a00f402791c500de013400b80e7049a4b3417c840f23e2019c9044061a40e02d485291fd21ba03940308a6b03ba47b206bc40107bd01868fe806d20ce00ec81180f9027a00f402781610ee21cf4030810909aa48248fb812b0fd64b341ef823d049e3ed498d9192816b00ec0b281b321ba00ec81191fd00da419c07c813d007a02d426a812b0fd61f5427191f72882061c7da823d01d217e205ac03b204601b4833928d0ee202d4b2c8a95051201ba05ac06d20ce471474f82f705fe456c54a92a12f52393414885d10c5d00ee01d90dd01ae02d48529207035a3d446b0806d2b06419a06bc0d70aea481a06bc06d20ce437409f80d7240e065c0d690a51ea2037440481ef09aa1fe48c7938d23e229d48fe40d7a40e4374024815b00da419c09f8e9f032e042485291f701ae144c8c783fd083a47c48fe92090142448406591c504a20e3c723919305123d4206bd0dd00da419c0cb90a509aa48a43f381ad271a557c7a840cb8dba505a012c2f700da419c39e8e81004902d60cb92068147012486e4093a33a3c9c700944529f64c32048c0e5081a04ca047c583240d01ce0d38f5080db072c036406380c63d42036c06d00e6078c8f681e11f6a0ac415b919322b6098418b94d728b501ce0f1825680db139c90184f123ee100c86e84d500923584099406981fe013c07294a080c703848fe4061a3fa103c39e9208809303948fe4013a3fa3d440ae80f310b6004c9048a1d097e00848fb91f124061124a4990230077068c903401390b61f548fe8f5101c2026c009912100c6012490190232b26419c0c590a5012600ec8f8841323ee51040e38fb480771f2cad640138bc23d448fe809b04c2004c2098069044200c4a0b40138f9647f47a880e10136004c20c91f1089201b2009d1f70bc23a7c04d8261083e004c81191310e2a1fec2d989d08027480c8fe8f5101c200ec0a48013240e01840c890a480c31f2c0308f5080db55a48528191240d01a642d87cb01c2408c20a8413240647c422488cb0169012642d80e101360ff4079806324060524ac984d310ca419c02891f70092456a031c3fd082a10648fb91f1073e1124b3f405d80ba1f14aaf405fa45a56aa02ec04f0076163c2c68068809b096c0654019803200f401d80631b1d006602681db0031013600c8e87009a36cc6ba81031b1e03e407b80911ab6066c74840199d0e01346d98dc901fe00646ba809901ed00666e480190126356c02e87db0fe201cc6f48e8700be39f40368e8b0832188435b86c31d2211640d695d31b1e3a0cadb84010996023c441934f251215d428b877102de39841c5968880bb01cc6f4804d1b6603fc74380e500da3a2c02f8e7d009e01743f3953504a61354ac28e991d061cec2008e61066a1ee200cc0731bd201346d980ff009e163c2c687ab00321f9c3fa8253009a36cc07f86210d86188c0b5816d26de4e0428b407380be39f40368e8b08323a1c0268db3009e01742c7858d02be01cc6e480ff0146356c01d80e101261eac3d387c501ae35d4075805b047a1ee420095691dba3a0a06bc04d1b6603fc07b40a3834e3a42039c05f1cfa01b4745841900e613540514073809a36cc0c58d8f01f200f4027858f0b1a238c3f387ab031a356c04881c11ae901b60368de91d0e035c6c7804d1b6601cc07f816680e73a1c0368de901ae363c0858d7500e6043c0c5819f1b91043e0268db3009e163c2c684cd0fce043c3d5410b9d0e01b46f480d71b1e042c07b810f8076060207bc0db00be39f40268db3009e01742c7858d0f5603dc3f3846708d604ac74184d52339042e06b81691b1d035e02f8e7d009a36cc027803d01f2035c26a84d700e63a0c6ba919d01b6119c07b80910132356c0c68dc881ef163c2c68ffe81af01346d980f9007a013c2c7858d11c61f9c3d58e91034e356c04880931aea076c6e4406d9d0e1034072856b00da363c02f8e7d009a36cc07b8d5b01ae135c74195d308b23a4206bc04d1b66238c06b87ec81ef01346d980f9007a013c02e858f0b1a07bc3fb93db0f4e238c04880731ae9035e02e898280e7017c73e804d1b66135426b95851d0501b6743856b01ca103402f8e7d009a36cc02e81ef0fee21840368e832ba610fc36a8467233a13547168f6f02163722036c58d0b16135c1f1405f8b1a162402f80731d16102410083bf00da363a039ce8700be01040268db3009e01742c6858b0b12101c1df84491d22356c0398e61034e37a40728e990e6e3a541288892811f01346d9858d0b16135411b84e31d0501ce2c6858900be101c1df84491ab63a4403981a71bd101ce0df80e50b1a162402f8407077e11246ad8041009a36cc027805d0b16224c127824b01ae390a036ce870892018e6ad81ad1d21017e039805f1bd208140208845011e3a2c0268db3009e01740368063021e390a031c04d1b66) (ReplayFast.packedGroup 6 0x3f64027803d28221664a8487670a660f4a016c13b2a261e643ac87250e5e1cec39c8387292247948f591e7081a02dc8c280e7049e00b417488430ede249c830804f0286415c34586810cfa5f2c77f915523c6171441085f0805b00b4040865920ae22c414d867d01a24a8c0ec40b78f320e1c39d949123ce479409d951301021d6485d869f0d4a148c04d81550c76405c86a9061057603e42b58e7f296e02dc8f0413b827609c412f413b8e72460485d813b2a26026c32086390f321d64392872f0e76044c1c3949123ca479c84d90d5118215aca9e8f4884bf1d641748843097609d212dc1070365095e25e827484a30c6c421424d846a1f3a0a6c14d203d035e06b94a3239d09261ba8996847b38043a2423ba102427211bc023166d047e427878081f703ec485811e8463096ca2e422f929a0a7a113c4a9030508862d092ec843312a437980a2842f0db41b88b42842314841c1420b8e9e494c96387c2840b1a540a581951315012e381804a840349543c041ff809e134a0efc7070bd507667cb82ac83a718e473b95330539071e07f911e838322747b8418783822e240c385631759061e0c38bab03822e242ab8b93037e2ea43ce911b220a2e9c5ae823b16f9061e0e38bad03822e242a68186838f07042b18b88830f061c5ce41c1838e2eac0e081d3030e2eb20e9cb7d038e2eac377856516de157408b8b92838f06fc5d4911b174e1c1c2c58d510a6a14f4a278b7d159a2e4c5ae8b490dee0b5488b41c1973a15445d6854f16de151c60a8b92837f06fc0e08bad0ac62e242b28b6f0aa22e746b18b7c8383002c5668bab037306e4a3641bf80162eaa0dcc8fd24a60dd4bbe4187830e06e42ad8b92837306e41b488d716f906e60dc8ee91691061e0dc8b4916de061c5c9932508ca2d720c3cb6f037e07040c38b5c83835be42ab8b88837307045ae81bf037107060c382a7172506fe3778b7c83735e747df418782f610c42ad85330aae4a445be8b6f1712129ca2b86ef0e0613e45d481870996195cb1f41ab8d361a8431d40f781ee14fa0cfc799205d064e2b38ca7012d063e127824122e906362608e228317240c4889256830f220c44292531206495a0c0cf0105de3cb20b4cd1f004634ea0b3c93707a5054e103832c829b5f648e1414982ba40220a3c179037104fe2bb87a4827307d4087413387f65b6a095cc7f26be30ba087c7a3021d04a62c486f505a65efa090c1ab1f750456260970a821f03dc2c2410b8e0612b492788fd0eca184430b912e821301ec13d910c82071c3c9a140f78aa211a407b853b0aee15d40e1852f06123be403140f788d214bc07b81fd0e9e070c2ba83090a7614e42bb8c550a9a339ca1087032d9a244c4888d6f110a3be45928d130dea35cc1dd939705da365a07bc54f08d214ec29c854d0bce2f8c2bd8cb481d7449409480f1053503a68d191d1071e439a072cb1116824cc457840d38cf222e4069920a819312ec1d7405180a601448b540b58da6082a051c7532481028616283d681270d142ff408f811a23ba039c4030c0501be383933a80db1d4430d406b80a20322034c72d0f41019e0d984770379018e69e80231a41012632b845a80772bbc1ec8bc6804b09ac1bd9434804313a436986db00421d0200cc13f00d1004e00980a30026481c0d3806280270064901806d20ce00ec81180f9004a019c7da91fd1ac2481c00984f90322069c8528f51099a1f9c3f5938d0faa485c24095ca802701b4833803b204603e409e811f0032480c03690670092135c8fb91fd081a00ec811813d007a013c3ef92cd00264714090824304a244848ad920904063182009c06d20ce013c01d9023007a04f400c920323fa10343ef92cd0fb24f6c02484d723ee135401292071ac2004c00b824f048248248ad8a9f1d01019e0128019039e3582012c0192406019c8fb84030076408c012806d20ce03e455040678032480c01d9023004a012490396b700da419cae9843f08b247f47a8840d00ce01ac852806f0f9217540e08fb480df0064901806d20ce00ec811813d0a0901ae07c956927521332033c019240647f404890dc809301b4833803b2892408a012c019240601b4833803b204603e40278025009256c48fe404980da419c01d902301f204f4012811f0fc6226c00c920300d6141a012c019240601b483384d723ee135401d80932d6d006603690670076408c07c813d1d3a0064030856900ce43740248025258607bc3fb87f927b61f6c471956b002212a437b82d3066653648e2881d0e7a0bc41259208804b018403390dd009215a403690670076408c09e803d009e57ec8fe806100ce4374024856900da419c01d9023027a100420791f7241207bc3fb93db11c655ac26a802480cf023c030c06700c201b4833803b204603bc0ee837123d9019e03091fd09ee01b4833803b2046429403390dd2b6e512407787d90e164ee43f7806f1f6a079403991ed02c229aa039c2f721ba07948f6914b217629aa037c0e52882404c81f941480cf0184852806d20ce00ec81180f9027a047c07787d90fde073c0e88fb523da02641bb889880c347f403690670076408c09e804f00c2022c1fe8419082a10748f891f72412130c264920700de238cab584d905ee019c0398191214a069c7a881150496091489094b922b501ce86e82f72412))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3a1cfcdef0ad63aaa09fc69f118100b63a69364800700b4001400b801604fa07bc00b01ed018e005806280cf002c033439d80165f6a137c00b04dd019600580648733002c4af439580161a72049c00b01250e4600590688713002cb6c4383801640321bdc00b12d50d9e005844686bf002ca10435d801626821adc00b149d0d5600593b486a7002c5054351801625521a7c00b12b10d2e00587a4867f002c692433d801634f219ac00b169d0cce0058b98864b002c5c6432180162f6218fc00b19110c760058b008627002c697430f8016342a186c00b15110c2e0058a848613002c5fa430380162b7217fc00b135d0be600589aa85eb002c60042f18016339a177c00b1a310bb60058b3c85d7002c5d142e980162cba173c00b1a550b8e0058d3285af002c5b942bd80162ed215dc00b18110ae60058cee855b002c62e42a98016327a150c00b19f50a7e0058d028537002c60f42998016350a14bc00b19fd0a460058bb08517002c69c4285801632aa13dc00b195d09de0058d4484e3002c60d425f8016325212dc00b1a41095e0058d1c84a3002c69f424580162b42120c00b168108360058b1883cf002c59241d980162ce20ddc00b0a7d06b60058c2c82e7002c637416f801631520aac00b16c505260058aee827b002c5e3413b801631aa099c00b13c504b60058d128227002c651411180163192083c00b166903960058cf481c3002c60840df801634d206bc00b170103560058cd081a7002c66d40bf8016335a057c00b1969023e0058b0e8077002c5f3402b801631f2002c00b1471000e001817b0eb21c94397873911a602bc42180d50056001413e9180805714b421d843d0636544c8ef809b2399001600580030e721cbc39d80af0eb2210c06a86590f320b44bc5855b0a8e0cbc0d481b10aae1484047863b041e174c333867d076202fc01580c50076034c06b8531000a2fd45e3945917b1035e00584432e6e20f49be881f1212039437b82f081a71d641b494910ae64ce201dc00b06c600ec06f844319bd00ee0058be917ce0dd4069402b817e00ac01d80d717d100ee0058363017e037c1b6803b19bd037e9f18651120a240c435881f0dfa38bc579402b817e037c07093b70dde240c442881f2f1238bc01540e1801602fc1b6803b27de2d0206fc00b017e14c40028c1f01af0dd401d4005a76e1bbc481968d0009035600585470aba1e9205fc1832d76035406b93b711fa494c05f40d78016302459793bb19dd00ee00580d3128e00ec97c8913105225fc5ec8c8918fa4eec58040d381ae0d8c32888b901a61bc456b40d7a76e1bbc48180d3110a1944bc4861481ab002c60592b11a6502fe99a8ceb25f102de0058bbf18ba2ba451d8c5e815f002c25d8003097a09d425a86e70e5e1c943ac873b11a605ec39c855d0a8e156c28f85270f4a252c82b92a90cfa02bc0da808f039607440a49125065902be13a8293017e02ec8cc8037026608340bf92ca814f037c9e8408f92965b92039c08d04ee14a41af843b087a00f61738036805b0d84001402b8c2a2c6c5828af50dde0ad2002c61517ee0ad45e640038aba002c39787250eb2234c001813f0f4a05ec2bf81b680071d64397873b0f321e8c00180050d3e1a942ab802b09760c3c421830b061a1aac21d84bb005a0d2c0539338805b1454088817b034e068c053802d2d763d2484d8fad20c2405c06a85ec805b00b401e9157056e3eba01ec03d1dd63dcc7c080e128f500f601e82b71e5d00f615b90892106413a016d1e51e92426c7d6908320c100ae001873b0aae0014352869f06821e8c3cc87590e4a1cbc39c802b0636210c1d384bd006e00b4374863b086e14ac292834b013606ec1448e7f2bd604ca016c003000a00ac3ac831b04ae210a015c6a50d3e1d64015843d04ea18ea002c00500060cfc1fa85fd0e5e1c943ac8003068205ec1d38739000a07440e781cb0ab60cfc1fa855723be00f425d802d0a5900f61fd873923021cec8ef868b0e4a00f40d3852d0dce0cb4892807b1fea04cc21f807323ea47ec8328fb30107135c06b4073a78e480480e918d23f2418c7d891f3027a093c91a403d8eb206ec057851f04a100b60d391bc800b000c0bd87a30e76155c3cc834b0eb21cbc28f855b061e0c2c08381e71cae06ca001c73b0e72001405b802d030a477c8c095130a2a023ca4e835b03c6074482b86810cfa5f2c2ab81e507f206b434c9051068a18240018083007a01cc8bd923e8107450c041816f0fe21fe408990cb2b6646ba089c24122b1020e84a8241211500f601e90a30ffe04b201ec03d2041000e304869920a246041ae949d068a1a2c0018113010604ec0b98155282105ce01e8fde8277093c1229086810703fc0b787f30fd2218c04182070b3217cc12782452286567c8a04113881e104483a40838fea1fcc2698ff501061ffc12790fe8007182434c9051293a0d1434581130276000c0aac5992a125782001c5f32822231c01e800100061fbc0b98fd28277104420790728227093c122904c81cf093c2f840b78d3e08444a4402d800a061439c9181000a0d6c0e882290eb2096a002c7990eb21c94397873b0e7204ec016864302261b5ca898759000a1a7c352809b0c7614840db4005897a00c4a89868b23be00142968387292247948f591e720c2405c20680e7049e) (q (ReplayFast.packedGroup 6 0xe2113c70f0aa2158ca438097251a0b3c3c886370c52449c20c8f0f070602dcbe840618aa2018210bd4870471038e8b2916b07ba085a037c70f0f221a1c9bf80970ac601bc055801f0aa2089c1288aa7052a2084946948719aa0b3c9479003002e038c1c681eb01ce4882113c0970ac601bc2a8873d083a089c9aa90e8844f1074a4541d389ae015c0eb8317211a45b49b190c081370f5c7c7406f8136007c387809726fe01bc00b946f02ba05047b2836d0df614c43a1824f1e11026e00f870f0f2218e404b937f087201bc00b8f0902ba05041b6853106c25332037c2c504a2335403784f9243901be1c6928e808b45c48b6856b2181007e2a8937f003e0b9c04b8d290c921c3c3c886871936060c71d855d1a0d007e2b1870f0f221a1c3338629012e4dfc2a8804506260aa405583dd003e485403785e111e222f446192f3263a21dc46f811b002e1a4c34b86170c8e123c23a833f056e1bec893916b0e86026c2ae96f3062e43bc18782f720e25644a76411b8d0e18a415582b122d63f1485f81d280df48ec08185e3067d007e2b180970aa20c4c055870f0f221a1c314937f2b1e0fec1fc947f006a0bcc21c960b067e178c00f40458ac61c3c3c886870cce025c9bf8551008a487c03785e108360f7491c958f07f60a547e7803508720adcb05917280df1c1c924947f24720f7464e84330b920aaca1686f115f1011638787910d0e025c2a8811b238201bc1138c9d008a2be2219c8bd0f6251b457c422791e222f43d8876480df154404b811b2382158c38787910d0e178420d83dd00de02ac2f181030e7e3164375886f125901be2a880970e1e1e44343856308361784219822700dd10ce2a884f703be1574684411b8ac61c3c3c88687012e15440c184a90236178420d843300de13dc0ef85331a1101be383870f012e1544081873f1a461b4c3b08dfd00de2cb41698ba08867154404b870f0f221a1c2b181830236106c2f086ef095202ac32485e30206537c2998d048837178464e80ab0bc6040c64c411b8dde1c3c3c886870cce025c2a887570836327408d942c88371bbc3a688f10bb622f43d8876113f25c1c1688d091a46147c8d9438f8916171c98088f08543409490a429d85760dbc171409d86b6036403180b30956027411b8b0b175a494469b428f83ca5cca132c29f041a0c9438296cd12224f1470282a102f219f48808361048e179436d82e51c324adc967423f892a122c0d641a58df6018a0a9d02f145610e2079cb9f17220bac5658b8716da09945a340b78afa1cec05b801b00c102de11f80f302a602dc39d873d03a24a34a438ee900c206a4167921f222241fa079c73b26aa10640d28060816f1cec39e86b101e60a3c05b8629071d06960d281a927c1057e1b68375053502de39e873b0d6203cc14788ff02a6159c0e8873d0e761ac4079828f1dd223fc0af82611f32393420c862f047e1ca40a981e9002606940d493e120220d0c30a80fd06c602dc37381cb065a4a3c1118215035a04ec1b68ea4847f4aa49aa841902a6030c33296a10acd054e39d806103e61cec39493e50c7218a40e881cb012e0694394873b03a208fc893946f2a260a749648152871f16d4a3742a58f46477400b838f21f607dc0fc84410549105e32893410f7910363a782c1257d101e37396d488071c2c4004073830a01ca200c34b02790fde1d382a7121e2d2a1f8c3a711210fbe38a892887c71bec0a187430c020d2a1f0c6511fb90f7e484891724d50f1645389090d8d0ef60f6849d0ae103ee16687a88133026407d42f38c0e0f141de416d931254720b5c22d22d903fe98e87b12eee3d6a051c1450f921f7447b95b70dee03fc3e487c50fd21fbc179825302d605b438584ad05a6028c519969687af3f342b58fc88433162410c43c1a93e467490643bf8d6e4c9a1dcc6792f36401447e938a8767209c31383ff10822294953439f873e3a9a1d7ca53121e506c9b8926a8757517c29843a7a63a1ec436343a597fe0b5459142658cea1bc416a8264870308d43a44263a906005a127c38127bd04f61b0801281031b4c274873f0102544ca7a846d03ee0e940db40fd827a03f45e48263049e1c0c2ab8614827b068409e424f827a03f45e4824f0efa243c3d8876284c72ef41b1813d01fa10cc5e4424f81fa19e45e441a18dde0d8a07ec0fd0aba2ef207ec13d0ac618542568565176e3d6c452890701fa2f1460b8761178103f609e80fd177a06842b28bb6834304f43248e3b06c503f607e8545177d0576079948281fb15645db855501fa18520a1c74500061cfa06ccb2701b20d840ae8143002505760ae825b01b2119462b86510de211144818909103e1ed40c6967517350636198942b0726083c16181d482bb53cc06c4143a7ae0d2a097c6fb0c02269a06ccc032b4e096c378949681230b4cb32408380360104923404f8cfe0632020d7d3008243ec048804f04c6073c1fa841724723f3c0419242809f005c0e781d121f9010604881270e26135421c873f0da61b2c37d8e0121f6073c0e281d1025e050c027924924563f3c85a80170822010406c80ff049e3fea097c15d0286049c04d90bb07fa0bdc196812f25921fac3f6889b0a060684924922b1f9e44ec12587c6834340dc0d091fa81230e9c87d924709aa5f540489242874f072c83e43a189f2) (ReplayFast.packedGroup 6 0x2120a9c6b10109048624883b7089500f6172803c8237192424588d0823310e4be59612822f06ecbea40b58db602d2050c36d014103c61b08210819310ec06440ed86d226b2075c47d0535026616c8402810b03b42b180eb0132021466e80f117ca59d45bf83a7121e4cfa078c0eb054e0212076c099196603c42b2809918f602140758117010a1bc407640f181d602140788d0102070dd41f840f181d60214085809919b903b604c8b0c81d703ac04c81fd01da15042ae834b00260d8404c8cdd14f60212076c0ed013202142ae8b7f19ba59d45868be501df0dbc1d740eb81d603b604c81fc81d703ac04c855d19b903ae3bd80eb0a8e0d2a075c01306c20264659808517ca28ec58640e383161d3410593c111fa0efa069cf6d2b4e1b041f940998132021406980e301d60ee468f40eb81c6026404286ef0ec623f49448085054e2ac2071c0e3010a4edc47e928901a602641a283a51ed9038e04293b711fa4a249a78565013212ac7ad95a715fd034e2ae80850dde1d8c04c8b3b010a1bbc307409981a6157404c40d38132021437780d317fe15943b1811917ad034eb488099810a1bbc3b188fd24a6034c04c85690801034ebcb8c1c8133034c2a880e301d602642a380850dde111447e80ed2cea03bc71d979b17ad03beb3a979b17fd03b604286ef088a23f492985492cea3dd4bcd8bf28133034c075855101c60264a1280850ca2184430c93b72cea23f45e2836f0efd02660698547010a194406980eb01da0dd404c801d17fe0ebc5914099810a184430c93b71e6a23f43bf809881db02146298f35185503ae042855101d6185c2a384fb01b103ae2a880eb0a8e347a075c5510a9e32b471d808481c7151c04280e301d603b40778c1d1ace153468040ef810a1bbc79a958d0a9e2f5a076c085169a0ee45d940eb810a038c0758bb31e6a153c5b840eb82f2038c1b8808506c2440416886db01d6086c0b48b3f0102087c19884690a220d0c8e140eb8e0a377a071c0850dde347c5cb958d17fe00745208c5281a7034c2ae8d0901a602142b28f391939034e0698c07010a0ee469840d3810a119462d84010aba4b04684409988ca2f5a042c0e301a609c404c8257010a09dcbdd856101d60a12071c5630109034e04296750522026412b856304ee0dcc176918901a502662ab8085810a038c2b28276810b02640b28297050a021413b80ed21a6095a076c0ed030a0262042c0850522093c076c2850132059414b827101da095c21394ed114e4df4ad382ec8133026412b80ed81c6157413b409981c609dc04c82710aca0a1417695a710822294075c81b01a5038e04282912cea09c431882ec81330214add8290810b021404c969104ed026604282970132095c1be8f0508ca05ca04cc0850566021414b870b06e61e0448a87b3062611940b9855b050a19840694085810a09c413b8379052e1c2cb70890f05da499406940858aa20c4c14b808509f2034a042c55d0aca0a14138829704ae109c38582f701a623640ef903f114209441ea8219241a0a2a037c2171d4101863818324808b090404781e72616052201cca272576117a018c15b1f31007e00f85630e1e1e443438667012e4dfc01c801728de0fe4030948302ba01140788031010a0504302809b00de0aba042c55119065a44090836d17d901be24580130b7e0d841b6830880c3025c01c801727da51bc2b185510a2500e600f80970ac60b14018c2970026157467283c526fa0d8458b95a717e5007e2b1870f0f221a1c04b801f00de0184071803109160f74919403180c200e404b8031058a005c022c0ed290500c604b870f0f221a1c2b1808501c600e4030801f26fe0114018921d054213e418b843900564f2c579403180623f3415880172906057407882af0c0900c673b86390c5200c40ae94788063087427c822305ee18e4314948329fe095407880eb2faa18140188153035e516c0e9903501de41c2022c039003e025c3a4815d0136050415b8044810b00e4037801f0ac64dfc7508085020608b48b8916509fa13e426b837720aa05440eb81e12002423404c8f9c820701bc04283dd0e1e1e4434382d707aa00e49bf8ea100c2007c3338b67058a13e43778f292859021601c870f26fe3a84030806f003e1e443438085020645ac91b822d09f22d9a081c70f0ac61e44343809701c50216245838f0bc2178c081816b037d018601c870f26fe0214750806f003e158c3c88687012e038c03083dd246e45ac27c822d16fd0216042801f09f201bc38787910d0e025c08d83dd18f5046e04b870f0f221a1c2b180e3242a007c01c85630e1e1e44343809726fe038c08d801702ba43bc2b5923281c74dfcac783fb07f200d4045946f0701021601c806f0ac61c3c3c88687012e4dfc90e80e3044e0f7491b958f07f23f3404282b104c5089e2ae8c9281c700e490e806f0e1e1e44343809703be093c1b68bd680731c3c3c88639007257fc387855d26fe158c3c88687052a02ac27b806f012e154410b806107ba48540ef946880c32dc41b892e280731c3c2ae937f0ac61e443438295015613dc03780970aa200e410b80e3045a2dc40ef8b9680730184387855d0ac61e4431b8629012e15449469487059e005c11386d30e6a04c401c851303c210641c190fc844f15442b194870e1e089c3b8851312e2))) (q (ReplayFast.packedGroup 6 0x496c63a4053835e03f40618455233a0a0441d80530ad63f8c8628f112172208a029c56f1e76469c88781eb00a6092c67c4149858a052424e848b02da004c387815501fa1d5c324878b01861d9448389090f661ed40a781e90ad605bc7a7872f11a650fc0d981db1f61053e07e80c30ade0e5c1cd814f02e207140e781cb035a06847be943f1e0d06b6786943f1f01068617e80fd0186071c23c87e72dea3baa0b8cf13287e02e47c487c903b607843f4823b038e41120b7c1e90ad63d9a0b6c5630155055624a81498c9204ee29b87648183151c09d9691018104ee954855d027603f424184950a8e156c2ab8471039a43e451d8c828277151c2ae81f9047205ec28a813b0592490c0d881af207104ee33785be8267109c9d64129ad2215a4060c2390279026607e827b053e026427b805f025209b40608c1905320a2c19e412984f613dc02f87230e5a03f413680c118320a64165833c81330a7c13d80fd0902017c13684f918320264060833d0532094437d844c813303f40e0825a80bf044402f80fd092a0a6c325832b0481017e337811100be0b8c088829b01260af407e854704b610943a9864b04d60b1499582990a9a0a7c256826d0d660cf42c486f30d1a026202fc11105c6153408882e30a8e096c14f84ad053603f41b682c5025216242c586b70d7a0cf414c871d0482412c40b85f725e23bbc111805f0bb904a6135854704b6192c32e88a31e4609b2088c0fd0aa2159411f855d022204a4325836d27623b443c58ea28223044415d41298846109412f411185fe0be40b882f481fb05b409982150e3604cc0d082ad02da085407e8565035a15740b783a106c503f6099816d042a044404280fc822304cc0b682150aca04cc0b68215043e04cc0d6816d042a15740b784ad0ea20acc0aa836b0e160b3c08897c3027608cc111812902910686099816d0aa20852099c2db0a8e068407e8361026605b457886f105b6068407e81f9265e09ccbe0967706d20aac5b242db826605b416d82dd2cf50b6e099816d05b62d9416ec1a108b10b6e099816d08a224243da88fd269e240c9e2881f18ae0b6c57886f1066202441c982dd185e3d6c40d86bf28920c1a16ec1a101fa0b1412342db826605b462b81a113d227b447e934f2a4a2364214842b06e60b6c16e43738e1604cc0b68c571cd20d8a0d0c16d02660d149138d7915e104ce1b186ef026615743b188fd269e025c0d08565070a2d4c40d8b58834304cc04b871b06d20d8c6a0969101f904ce2ae969101fa0684b83890525aa0d8c09983e482db05b41ef836907b60dccb6a82d10aae0d8c30a86ef09521c0ca0f416d87b60f7c1bf844f121e1ec40b683730ec60dcc35c86f1158e2b9c2d18ae082db0f6c0b6824681031b6c220808088a34edc1b1444f87be0da49e743df9dd20f6a0b6c37506c605b41b943db81fa0dbc1ed40e38dde1c0c25480e287b703f41b983df26fa5e6447c890e86e70524231845102aa0dcc382878112224f141ed8e050446113a231c45102aa19ac0a4845b858a568a22cd67501f911460a496750c6203f2227c2330275113638881428897112c3a143a587020e92225c1ab0e890e2610b821f0e1e4f9200fc7890f1e007a11fc23f071101de218866500ed0aae19889031212207c3da942b0726083c16182aa83f308e4009417783ee07e409c8177062605a40a94447ac3656842964315862a127ca5a43a78f620e9c9db81fc888700ac27c831e87d3122c33685790d2e185c2f097a708dd03fe32480ff09165d0a1eec0fd01c20eec01d429784160a5a086c10d07b9016e1f4805a826704cc80589cc888305f4b06443d81aa00ec81e808e840b19aca2383970726081475c443b8762095a1d1d5c528d908f61d195bd047910de0f3833106650216a428084851f0a3c04242a5854a02121f7c3ef010909961328084827f04fc042412f825e0212027c04f01090126024808481f703ec0424433925202120c6c18d010908be11780848327064c042400b8d16002a0d5c1ab010910767088084833f067c042410f821e021209cc1390109045608a808488373be40424109821202120eac1d501090e76345839c8807443404244018bca02121fdc9a501090fce3458462848f091c04243998d160e621cac68b0729001e0038084821b043404243dd9faa02121ebc68b1e110efe2c3808485470a8c04243b78a8602121d7d73301090e968de8084871f39fc042438d89be02121c4c68b0711097612e8084870728b40424381898202121bece2301090a0e141808481eb03d40424135826a02121bccadb01090dde926808486cf277c042407b80f602121a5c62f01090cfe1b380848627110404242f39c9a0212176d7b101090b66bb58084859f305c04242cdad4a0212165cabb01090adebae808485675aa404242b18dca0212155d5e101090a863708084852f539c0424291a7220212145ce3f01090a1634593ec84ef276c042427192f20212131ca590109095e44f8084812f025c042425591fe0212119c233010907ee0fd808484a317d4042424f8c02021211cc68b0695089e2fd8084843f1e64042421d8f46021210dc6810109085e33f8084842319f4042420b8cb202120ebc6570109074e3298084837f183404241738c1602120b5c2cd010905a6165808482cb1abc042415d8d52) (q (ReplayFast.packedGroup 6 0x8400082e30a8e0364255835b058a0e7400b824100c61bdc00e829b00be0b54a12801304f60a1c2a3835b0a9a4664b5e829f0bc227e414c401d84821194b3a86b3057a494414c400b80420014000801d00161194b3a82e901fa09142a381e70956417c10685a30ac20c72005c01d0cd60b14010800d0002012c174834f06a20c0c106854706de1c0c0f392fb1226244448b8045105222dc44687b5284a002c21380c1072e0e4c1b2804304865e7a025c0210002012c2a682ba809700841f9401d804200340028001003a59d4025854705760a7436485570571012e00e967500420014000804b05ea0c3c9dd854d05e1012e31880010162008400e967501fe153433582c505fe0be418483210142109c489891125aa20a445b888d0182012c24783750e06047c10083390085012e335804b29861a5c23786190a6217841ea964306ea57c207fc631057502c6002801d2cea008400080b105764eec2b082b88163001400e96750002509407e864b084a417c2a6830904d650da00ec0b10042001400082eb0a8e0ccc07f94f3003a270407e40ff85d60cd49dd854d064902c6335845a81434c2418440218162000401080a1001a15a411c82c5002e0a14a47824103f25ef48c8822525b902c60008021068a028402f800d000a15a411c92a901b20b1400b8285291e0db42558613048207e48c887e5044a0cbc37f81a50e850286010800500020dbc05080b12efa243c98e926d01fe206c088861924fa079a088c00500420dbc050800101625df4487931d122603fc40d88b7073215e207fc36f04be0d5c06dc02d063902c6058842d0186199401080050002117c1d8856106de031cbbe84f91222243c442888d24da209c0698346818f18c410640b1814200342b4823901fa06ec24a92428143156c000800501424aa407e8f150aae0c7a050c02106de1d4c006856904723c5c050891281574aa407e40a1a552122c07e8ed101610086006856904720b1400b948f050a02840bc967529620d840be83d7024a1b4c36d84e9004201f40d940a1801a15a411c82c5002e0a14a478001000a0a6c0af80a106ae02ac17a40a181560bd421380a1064102ae954855701fa3c5418440a18c4a15a421280fd279e030c48992d51ed60abc7ac856103a2144c302400d800a0004b4885650aba003419082f50aa20aec1d085630611003600280010aba0284055848b018e0b14006812d0c8e0cac0f3400d891619b440d842704d2228c32392d5105222dc006846f0d2e0fa42e280de818f02840558001000a1bec162848b0cda157406381e71036109c45192d5105222dc006846f0d2e0fa42e281d8818f122c2ae95a72322447441f8841065e22dc452869710361784199816d134d02ae050866d000215742a8830b061a0c3c16280ab05d20b54ad391910fae20fc19d8339018e20a42b195fb057203062448132815700042a882c508a60ba2050c0010aca0e541b6866f0aca5a4408885510552030c18e82d5223a1f5c16b82af070a158c05584431ea900b630e862505aa0dbc18c8348803f0ba4be482ea80170c741a9832106de0b5410240058002023c00f802b0cda00b405780a100761d4c16a863104da157405581fd084e001438380bf2b4e09ac7fe883f26220cbc93d80d4800b00ac047802d015e002c0c1803b0c6209b42ae81fd084e0d7c055808f00760b54245866d000a0b14ad38ffd223a114c41f883d065e052c0f692d5105222dc21e927b001a11bc34b80bf04565662050c001003e0284015400b811e00ac2a8826d0142002a016c02d00760286b48826d08ca59d407e80d71b722ff2016c6310ac609b200fc565000209b4047855b0ac207f405796f1121e4c747b880fd08ca002e318803a8003028400f80c101b200040058a4301b659d41a68be88003030400f80a101b23594000400b803e028406080d90002192471d80010182007c05080d9084e002cb8388fd269e240c40f8905116e19245888a431706024401681830af23f6c07f811b05920b1c28d84111b0d00b600597071206207c050801f16222e0ca15820f018203640118cd32d7a3364016940f0f6d036e8058a3e81430924005c0010c921ae4a6086ef018207f2000c0c10002002c00f80c10002092406c4033917214c2005c6ef03f90006019801f000219bc162813d001602841ba81290a9a05e40fa8569003a0d84b3a80fd036e366c24c815121b642847169064814300cc00f839d0a9e31fa029c17906c205f4b0681b6800300cc00f80530ad25a0c162866f0c9209ac509836d0142205c42488dd032a59c415f83970d2a1a4c06d814b081e07bcafd87f700020cda029c03300a6509432488b90a9a2f34bc08bca825319ac324969312ca236c35a957a80a7072407e4033803e192411c81f90066014c3b28905116e04a416285ad002e178414381030046466460940538066007c0fc836115b206e460540338c920a9c00f899b0c921d9448292d512ba0f9200fd6910aca007c019855115f20e8c5e84033803e5a44060803300a623f49448551163a569c5fc4053a8da154458e4033803e192471d85510305007e324801f091604ea00fc563058a5a440a48569006605542b287570182164c00f86490eca241c3d988fd269e03f433280c3077a053c210861d1ae216fc24d926308be06a4029414f91b2) (ReplayFast.packedGroup 6 0x3407640eb801a03aa049c00d01250446006915e82170034a484105801a5d3a07fc00d06b503ee006833c81f300345c140f7801a290a07ac00d17ed03ce0068c8a81e3003458d40e9801a2dd2065c00d17b503060068566817700345c740b9801a325a05bc00d04d902d600682bc8163003414f40ad801a0a6a052c00d0531028e006827a8143003412d409b801a090204bc00d160502160068ade81030034609407d801a33da03cc00d194901de0068b3680eb00345884071801a334a037c00d17d101a60068c7e80cf003465b405fa28a02dc803405d801a0e1a029c3b10776519407e401f80a6000400f805d00ce084402b800d0002014c00f805d00ce08440bd96bb00de302c02f80691a4e03f4376855b082e3282037c679042205ec1dc806901fa01bc3518ad880df1c0c2ab8bec80d314cc03b4067801a34b403383b90a61019e0068d2d06ea19e403392f91222245c40f87b52cea2cac5cf86350319019e0068d2d0e0a59d45cf405f801a000410880a51662118407e405d80a6155c006801f0e9a014c02e96bb00be302c6788b3105aa569c41e82c10305017e380867525f2243c3d893b703050176006817b0e9a5b54776846505a20da407e8651030618d42229337120633c41608b3080b3010c3a0401f801a014c02c82bb05c60dd402e82e7266a24449e2800d05c659d4175822d003d0176000821100af03c420040558416086c138825506260452029c05500a6015c02cc00d05c60d1407f82e880af0ee428c4055801a001c60596bb17f20aec33c977f0305014e0298055000e2fb45fc810b0575015602983b905721c0c1ec82e880a70034171800718162cc4b5d8d78809b09441bb919d0545003600085630019011e3288b0b26ed00c6b4a89568043156c2a780010436010c02581bb0042082c1c1851326aa056c018807b0bbe077455b40318a9e0084000821b04160e0c9aa804b037603f400380432d320004006815f00c603a41dd91ab02590086023854f009606ec0038001001a057c14691e90002011c144807b0a9e0a3413f80cf0416001c006815f009606ec07e928d290e010c1c38063004201340a6803100d218fc147404da356079a010c7150376086c12a81fb02ba144c9aa863b0e62056c21a91cd06360082023c54f009606ec07e80070002003410d80430416033c0af804d2d32014c20a83e70522011c147872d0e460e1c31f8435063618cc9c280790759014e0dd804d2d32010c289935502b606f48e6828703ba483c8138064809f00d4acd82f30469013612b807b0832013414384868097000410d80f5009e095c03d824f22460f1c1bc918f009a1c8c02595ab0406030c028c0cf050e00dc0ba81b2809f0004216804b144e0042025c001290e4a34025842d01ea001c006821b00860bcc14783af12ae073c0ed9491018610748c781b310760a1c7338e0f1b9e36544408074809710b4a0281e1075d010e39d800e80430154319401d820e044c07080e5277a0cf2008c0c30839003e00e8021016e0584000800f0e7a054c00e8575251a1dc41fe82611f320d2c008841d01fa06ec6bd8043035e14541308343050e0bdc93789b500920c5c028804524e605140828f2d089244d2024d26f136a1e34022927324ee55ac07c87eb03fe3cb4a1e9084808b42ac819947b1ebd010e00081fb016e032c0d940218362004a00ec0010e7a054c1a5801103f61cd4394800f02c202dc02480fd27c201f438c9160801f004400080b70e7a0d2c0078197033606742ba841d00cd0036006809680231ca400081610832144c1fd84332d31003e000873d0696012407e93e10332004a006c5650002087c00e82ed000200740eb855103ba0e24006870f043e085c0b98165001e4574bea815b231e1cc403e845c801f0e1400680010aa2078c0f281dd003a087c1c4870f042e1d5c0078011035e3582008c385001a00042a881e303ca077400e8389043e1d5c10b870f001e015c78e80c31dce0d9ca3f843f00b23fc404d860523fe175402e80a2801f030c773800103ae05941b3947f00de10fc398873d0f9a06cc13e82870816003c4e583291f55003e7d18fe9004202e43e488310fba1fa40078e5520ed003e007833104a655ac7f0400f8022003c80040219e023c2c0c088731e610076000855d0712003410f8217003a008439880f72fa900860008217043e003400e817303ba00840cf80010712000410f82170aba0df4027815b01ee4732010c0010712087c2a8855d0e7a045a00ec001002b082c0ae400d80020b3c10f83850aa215740428565002a0a5c07e80f3003a0034413884126fa22944848f690d7212b47df82b8802b00041b381832df603cc00e8827107a210445280211eb60052010cce10432341200ecbed15b20eac5e8400d887e32341878d051722108c33d911900e1001e00083612cea001c10e8177038605e4a588081036d001e1b0800108ca091c77494b10dce001c00e819303c600344f8802101ee051a010c6e70db61b4c139817d06c21d6c05d803d06020ea412b8401089604fc10380ac803b074477440079dd2074400082472cea52c436d825d016a08cc37386d308ca09cc3ad801d03260034274873f13e2544c1038a6f000e075200ec27306c203ec4b8838d001b06ec029400b8a1e04e2002c6fb17e10006002800d0016)))) (q (q (ReplayFast.packedGroup 6 0xac78f84c705060cfa015c04d05de0dec04d401180020d2c0084027813a005c0154025813e009c04e804d003e158405280af0042396c012921c814b0004026811f0147031c184409f8002009c04e801701821c4c04f825d0057029402680a3011e00ac06b80d51e2e19dc19882d3213e1bd44889449103e0242052c001009a079c12f843706663c5c38282d312224f1418282230466381417740a3809a0d5c213831d0abe0b5a04fd67500d6013404f808d014318c4047409f809a026631881e6811b01341ab862b01b501ae026832105ea18ac01d4027809a0dd4000801709aa030401380fd085a013438187811222243c446926d00d612b426d83d5051e012c90e406b8002079c0fd82a104ce09cc93e82f4804f005c026809d1e0a079c01382f5277607f2013c017000d00960ee81e503c642cc0138fcc802f00042ad801f009a155c00b8375279e2444442802503a6095c12780590762012408f83c12f160e4407e80659cf65e2437b831c804b000400f804d002e0dd42ad93cf122222144898d6f0aae0094024978b01fa59d414b805f8002013408f8391203239ec0894049a00e003c8a24025800205ec3ac804d0bc205cc1138099004a03f40eb85330862345c046863b22ee5872012c04d1e5600ac057887d017d005e000804d0ab6155c00b8059255203f409286792696244c48b8d6f0f6a01240128439065e0e4c1618152804b000402685e1044e02641ae8024809300042ad801f024a013433c934b121e49b42ab801700b2017c0e881e3122635bc95480fd05ee004c0079699052e0d7414a80490bc20264012cf2b0c9e00ec012802a809300040bd8515228a0d2c0a9900320220a3414381af009235ea02cc0010e2a1bec12780590835017e092801302f64aa402f921300ca569c1ee405fad32111c0d48140802f000400f804d0026156c2ab817b00be024c3c0805d052e245c853826f07221ed40548017001a014c90992a92d320f4ca639304802f000403d8257049e0a4c1438ee3233a48847ac801722ca4854202806a813b0dd4026409981be03945558112805b0004016804d01b2093c086876311fa4a24011811b000e0226ad38080805b000412782270112001c1fb809903b214c4016836f01370d5c05f40998002089c2f08737049e1c84044800707ee1ce404d830301c24d9c489937911ce225c1ea800707ee4d6419a822301321bd49b389110e0203fc6b9809f094e22fc184409b8bc24d9c489890f24da1c8439c95a726f2239c111870126b20914a18809985a21f3a044c375000e00cc17781e705ea1c041ec40338066022499a94070c32243c58f93f117f500ce687864d0065022638086712416501ca044087944e45dc4f8404f8ac2013c07e855b0131013e2ad80010136021c028842d03ae022410d80c3056e00e41e782f308fe0a3c02781e10142058c1a0809c81430564191809c80a3000410d807b04ae100c1e38289019e0e3c1df812300a1026e043808907e9026602680d925824964033404d809a029404d809900c7155c003404d80020134031409b8002018c04d804d84220134b0a409b800202c402680b5014a026ca2f8099048e028a04cc09b009a02d419883eb0159018e000804d016a026c03180070562015c05182110aae0294a2f80b080c7013404d80ad012602dc03180990aae02c204cc04d016a03ec2c4892e809b02dc026855b0002028407e804d01460424058811d003e5164052821100ae026208ec547009904262ab804c81430004026871507f6007c2ab978b0ab602c436884a70dce028c27c80a105e6029447982210bc2088c0a180430f9d0286000855b2f1610c429981d7103101fe2998188809b042400080a1009a02c409584ab0136018c37b82d504ae01ec12783b1041e01fc07e8f69205a228427b881f11aa2fc203fc00100c601ec107824f04ae026c37b812b009a02c41e480c300fe04bc4c3850d074901fe197807e821359d4056404d809a007c000849301420fec1f78715025603f48cf80fa809b013437b809a809b000405084f909aa042438a812b0042028c0ef80a5009a018a084c001014213e408480fd220e40b421d80fa821315a426a81092d3e0302084c001021213e4050806304ae01ec12783b11ea6028c1438134821313e42b484d500c6000474782570182115410d8108821b1bb43788076817302e4011807880c322e45ee405f8e0a018202dc1d1034e00040fa81f303e2073c09d805b0182086c21682b708fe289ca308df31e4e104c1db82cd04c208f202dc10d09da12e425b800103e207cc189805f09c252d436f813b03ae06a40d3805b083e115413a822e821b158400081f103e60c4c09d81cb0352069c086836706961074764811d13e1043600081f103e60c4c0d481a7021a047628583a4821b158400081f103e60c4c09d81d70396073c00381a3032206a40d389f1236a043420e811d0c5a0ea409f810b07961cbc22b413f8c5a22cc0008257119e4b241188843202e41848f091e705f617a209dc1f5037504ce011818681270d5404980ac803b07b4bac400d801a0072096c00d213102660068098825700340d24129801a0f8a092c00d02bd047e0068264813b003404e40d9801a036208dc00d046d0456006812a80c7003403140b3801a02ca011c00d004500a6006802881db) (q (ReplayFast.packedGroup 6 0x95c008812922461f349aa838f000d00560008029004e00540e98005003e156cbc583c101fa41b448787b12662008c73d80a280530004013801504ae0ec4002801f253a03f4ae982f31716156c3c08911121e22143d8933100ca047a013c375000900560008759001e0054113817311ea009c085800106d21d6494e8073298e14840d58279007a03242ad83f8804f00040078759002a23d41688005044e2e2c2f08027253a03f4023906d122635bc795810701be103407240278ab600040028015044e2e2cbc580fd003a00960238022802b001400a855b2f1603f400d801d00464cc447e925327ce32142848b6880470c8418f93bb0639007600f8e7b1e2e244c487886b0f625d5c99880e48037001400f80930dde0ad41f640178e461cb431940158002003c0018005003e4a7407e96d505ca59b4a43855b259e19e411990b71222243c44287b12662017a009ca8f2c3252d2008c001049e095c25d96332969001e25d84bd24d2096429980bd036900160038005009a007c00993b7120e1ecc47e92891206221437780110e2a005400b97890036014c04480768037007c03f855b01fa198480c8078802f00440098005000e03c400b96d701e9005eb33804c802b00040078003009a007c9db88fd2512240c44286ef04ae1bec09783b109ee5e2426580f1094e1b3c00b400780020014026801f00264edc48487b512062214377801105ee0364003801d04360094011801b04ae04bc1d8832f2f12005416184028037013400f93b711fa4a24481888d110a1bbc03e801b0101009600080110026001406c8007003a041402693b71206221437784f70096132c07e83b10776496412b807c803b013479c801f276e23f49448903111a221437782f701e6032c00dc0d327f9001600080630036155c06c800f0022004c02686ef276e240c442802d0956008c79c88fd2512207c00e825700f60ec410784cb09ee00141978dbf0ac2032a00ed6750111006e02680130aae036479c8561012d004e03a801300ce018c03780cd0099004e009804d00ea1bc400896d70ab601bc03492a9082e03f2009c00100ea1354026800f005a036492c80b3265e03f489188fd269e5da403481350096013c1c0401180020044026801f00261bbc9db8903110a006c05d97890762095c0c3802300a6036200dc001009a004c9db89090f6a240c40f86ef0022006c0bc8371003a0634078401d80020dc4026801f276e240c44286ef09525e2438583b104ae00741689100803b00049e2804d0e9a4f046fe811100ee58a4119401b8002013400f93b71206221447e86ef0e9a006c6b384a92f1202145c283b104ae020200dd28901e2005ead380f48027004407c806700021c2c07b804d0e9a007c096807505a6004c048942b041e01ec059807101b219343b08213120a240c4358d732552156c25780fd00d2108c2408121003a2342009c075009a207c481932e80231584031804d0aae03640088f3901f201bc1d9804c8023013403480e901961bbc1ff400f802e02ac00d80170aae003c09e805d00b207942798011003e2c2c9f188fd24a6240c4428369279e004c012807900d240640794025800217849f189090f6a2414435865106d21d347db883522d2108c37e928101ba07ac27b840908720cbc1888393031e039c05380952c91004e328843f022a4d04075400f802e5f040008013002e00440128533035206bc0d8800f049e2c2c0008017049e531c07e817b0a2a007c93789b5008a49cc0138f1d28f61812013c0010036093c2f0801101fa194400f84f70b9645a4224811506ea3d62007c0010022005c012853301fa194400981b1035e155c0bd8515003e009c27b800f07c2172c0a989b5050e01ecb4c804508923d1c1c58f58804f004c01281b1035e06a400b817b0a2a007c78e86051df651ec4da948921e900960008017004a404431b834b0002007c0df817307ea5f5400081bf02e60fd410580170aae05ec289815b239a0592012c001243e005c2ab801f0dce01240df817302160fd4bea81310a25006e2ad80178002004400380170036086c1bc800106ea0fc414b8032803700040128017000e004400980c10036106c585876311fa0dd4929928907e23c5cbcc8bce804b000400b80070022004c01280c10e26006c13180270206507401940278002007c00980250182006c0fd8211044e020c0dd834b079a0462012c0170022040c00080110436005c003941d03fa4edc47e9253266a009417983672ba60de407e81bb24560eec5fd8aad030d00962cb8b94802f000401280d90022004c00b80c10036106c05c812d0166109c246402581b2001c00b80c10002004c00d871304c600940118080804b0004009801b0e26098c09980010022004c00d871304c604343b188fd269e0f149be936f0c4a496c0594017802e000400880130036086c06c804b01fa4964012837900f900963b088fd269e4b0401440178002013c02a4015aa6e03d2008c011004a13dc00b801f002a03040dd8040802b000410d8015000205cc0df83f50022009427b8017022e007a008c001004a13dc00b804d003e075c00880c105b210b412a81bf049e0fd41ba80c3028200e414740118002009427b871304c6135404e80170ac2009c09b8011144e021c36581730e7d0046000871303ae013400885e1044e) (ReplayFast.packedGroup 5 0x265f18004800f000c0608001085a003c001802d026a075c061969f02d65a8402d8007075e45bc0288a26800f001c001804b0002003c01681352d3e016c216821b000a007c0f2847b05e653fc1e68375073d001e00080c503ae030cb50800f000600b409a816b02d2033c1198f2703ca0784003871500620cb40bf83c30635001e00080032d3e016c007804b005a04d4002801f06ea41b448992d5073e0a841ba82c304ce3daa001c0ab0012001c328800327c623f492980051eea0182004c1852b76001c3288003000a0dd49ff93e7267e2dda003c007000a000c050803a800f001400196750002015c15882110721000e0078003000a001c95480fd0012003400889111ee9004616f8005003e1c0c38a888d25c2049c1bf8326801b003c0018007255203f4004800d000a007c73d855b00450036002801f0e061bbc32880e326ee062c1688369111a461ca714009800a00540078003087e0024008817b000e001400980e48013000400f843f0012003c003871500061d64002800d03a6095c03d86fb02520b2c85786cf09ee0ed420c855b05020894724866702ae03b49a5890f122a1ec43d9933124ce0c7a006c005001a039400ac6ef144900360bd8007000a0034009c0130ab60c7a009c01f003a10bc1b782672bf20c22006c0051c525d32004c00f0006001c38a817b0026005407e800d0776006c00f82f70eb200143a780250e0613e425490191006355c0048883110a0b44125803f111622bc00b84db25c215bc2b690a9080a0062012c00f0006001c38a817b0026005407e800d0776007c002855b06b20094ba685bb11fa5e6c5e640258002003c00180070e2a05ec12b801501fa001418f830906da0072006c55b0002007c002817b001e004c12b8003000e1c5400a80fd06b200349db88fd24a64a240128e7b01c62f4c16a8afa804b5e645f7401b8002003c00180070e2a05ec0098257002a03f428f822923de0eec2ad80010976003c0018005062a003417993b711fa494c9b3853119e628ec599401580021d640eb853308624a44b0e97150dce12ec25e863b006e08243e74013a552003c001801300225682009c001001e574c17980fd0006001c38a817b0eb2001400f80130da60b8416f801500f604a4a43928d0f9a58cc20c802f07ea144c2ad81b302ae255c11a80d105120da46eb93cf0902243c01187b1276d0056b4c94c72cd9004e00095d305e6003c001875902ce46cc04583d1006a0932003c00f0006005425d8007002651942ad80fd0002009c00380150976003c0018005062a006c179801d17160092013c4070029001e00080150db21b4400780030eb2))) (q (ReplayFast.packedGroup 3 0x2340474011801e18c40024007800a001c0068099001f0004006800705ea0014007800d0139003e18182ff05f2000c8b188a500d609dc298803b0e020d5c37b9399020201b2006c0030aae0034002836f054e003c0088af71e2e0e9c487401180020014153800304ee2c84380867122ce07f2007c00501de00360028007020600245e78677074e243cbca40098ac2000a003c5570007000c00380fd27c623f492997970009000e00380fd0006001400482f10af602ba004c00701fa000c002800917c607f2004c0050006007c00381bb01fa13e473d800904be00841ba9295243607b40ee81e303ca42c483c913d1f95) (q (ReplayFast.packedGroup 1 0x15340018001000a002c00380430aea0e0415240078006000409c400580061444000800303ee043a001c00300c60014007836f001e003400480070022) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39178 : (runProg 6 (evenMask 217) (s39178,get4 s39178 0) p39178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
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
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h46 h64 h78 h79 h86 h87 h90 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3477,(R Z7106 u64 64),(R u1 Z4 1)⟩,⟨Z833,Z4532,(R Z7761 u30 30),Z833⟩,⟨(R u4 Z1825 4),Z5564,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2703 124),(R Z6348 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z168 68),Z3696,(R Z7297 u30 30),(R u68 Z168 68)⟩,⟨(R u86 Z1107 86),Z4658,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2032,Z5717,Z2032,Z2032⟩,⟨(R u117 Z2835 117),(R Z6539 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3875,Z7490,(R u1 Z404 1)⟩,⟨Z1351,(R Z5371 u90 90),Z1351,Z1351⟩,⟨Z2255,Z5813,Z2255,Z2255⟩,⟨(R u57 Z3010 57),(R Z6747 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4364,Z7641,(R u78 Z633 78)⟩,⟨Z1592,(R Z5471 u106 106),Z1592,Z1592⟩,⟨Z2492,(R Z6100 u64 64),Z2492,Z2492⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6922 u30 30),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3569,(R Z7135 u30 30),(R u65 Z23 65)⟩,⟨(R Z914 u90 90),(R Z4563 u106 106),(R Z7796 u64 64),(R Z914 u90 90)⟩,⟨Z1871,(R Z5653 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2731 53),(R Z6398 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3737,(R (R Z7358 u30 30) u46 46),(R u65 Z202 65)⟩,⟨(R u86 Z1127 86),Z4691,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2053,Z5737,Z2053,Z2053⟩,⟨Z2896,Z6570,Z2896,Z2896⟩⟩,⟨⟨Z464,Z3970,(R (R Z7530 u30 30) u64 64),Z464⟩,⟨Z1387,(R Z5392 u90 90),Z1387,Z1387⟩,⟨(R u111 Z2323 111),Z5837,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u124 Z3083 124),Z6794,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4398,Z7662,(R u78 Z690 78)⟩,⟨Z1680,Z5490,Z1680,Z1680⟩,⟨Z2579,Z6150,Z2579,Z2579⟩,⟨Z3304,(R Z6972 u30 30),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R Z7187 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4586 u106 106),(R (R Z7838 u46 46) u104 104),(R u4 Z976 4)⟩,⟨Z1925,Z5672,Z1925,Z1925⟩,⟨(R u117 Z2751 117),Z6450,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3789,(R Z7422 u64 64),(R u78 Z269 78)⟩,⟨(R u23 Z1154 23),Z4730,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2140,(R Z5766 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2922 57),Z6634,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4284 u90 90),Z7571,(R u4 Z554 4)⟩,⟨(R u124 Z1430 124),(R Z5417 u90 90),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u111 Z2428 111),Z5865,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u124 Z3100 124),Z6830,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4474 u106 106),(R Z7692 u30 30),(R u79 Z733 79)⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨Z2618,(R Z6232 u64 64),Z2618,Z2618⟩,⟨Z3357,Z7014,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3642,(R Z7248 u30 30),(R u4 Z150 4)⟩,⟨(R u68 Z1013 68),Z4626,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1974 u104 104),Z5693,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2787 117),(R Z6493 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R Z7455 u104 104),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),(R Z5352 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2216 111),Z5789,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2941 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4311 u90 90),(R Z7599 u104 104),(R u68 Z592 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5450,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z5999,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6868 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4500,(R Z7733 u30 30),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1788,(R Z5544 u106 106),Z1788,Z1788⟩,⟨Z2666,Z6294,Z2666,Z2666⟩,⟨Z3418,(R Z7067 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7110,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4546,(R (R Z7768 u30 30) u64 64),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z5570,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2707 124),(R Z6361 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3713,(R Z7322 u30 30),(R u68 Z172 68)⟩,⟨(R u86 Z1114 86),Z4667,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2036,Z5723,Z2036,Z2036⟩,⟨(R Z2857 u87 87),(R (R Z6546 u30 30) u104 104),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R Z7495 u104 104),(R u65 Z422 65)⟩,⟨Z1366,(R (R Z5375 u90 90) u106 106),Z1366,Z1366⟩,⟨(R u124 Z2274 124),Z5819,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3014 57),Z6756,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4374,(R Z7645 u30 30),(R u79 Z641 79)⟩,⟨(R u32 Z1611 32),Z5475,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6118,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u111 Z3245 111),(R Z6936 u30 30),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,Z7143,(R u65 Z27 65)⟩,⟨(R u23 Z928 23),(R Z4568 u106 106),(R Z7806 u104 104),(R u23 Z928 23)⟩,⟨(R u53 Z1888 53),Z5657,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),(R Z6410 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3756,Z7372,(R u65 Z214 65)⟩,⟨(R u23 Z1132 23),Z4696,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2906 u104 104),Z6582,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4258 u90 90),(R Z7535 u46 46),(R Z514 u15 15)⟩,⟨Z1391,(R Z5397 u90 90),Z1391,Z1391⟩,⟨(R u111 Z2334 111),Z5843,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u124 Z3088 124),(R Z6800 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z694 78),Z4408,(R Z7672 u64 64),(R u78 Z694 78)⟩,⟨(R u65 Z1698 65),Z5495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R Z6166 u64 64),Z2585,Z2585⟩,⟨Z3318,(R Z6986 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3615,(R Z7201 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z4592,(R (R Z7851 u46 46) u64 64),(R u4 Z984 4)⟩,⟨Z1937,Z5676,Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z6456 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u23 Z297 23),Z3794,(R Z7430 u46 46),(R u23 Z297 23)⟩,⟨(R u32 Z1202 32),(R (R Z5317 u90 90) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2156,(R Z5770 u106 106),Z2156,Z2156⟩,⟨(R u57 Z2929 57),(R Z6652 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4291 u90 90),(R Z7577 u64 64),(R u4 Z561 4)⟩,⟨(R Z1469 u30 30),Z5425,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2432 111),Z5923,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u124 Z3104 124),(R Z6839 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4479,(R Z7699 u104 104),(R u79 Z737 79)⟩,⟨Z1750,Z5531,Z1750,Z1750⟩,⟨Z2635,(R Z6253 u30 30),Z2635,Z2635⟩,⟨Z3375,(R (R Z7026 u64 64) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3671,(R Z7259 u104 104),(R u4 Z156 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z4632,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1981,Z5698,Z1981,Z1981⟩,⟨(R u53 Z2807 53),Z6502,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3835,(R Z7467 u64 64),(R u68 Z361 68)⟩,⟨(R Z1282 u90 90),(R Z5356 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2223,Z5795,Z2223,Z2223⟩,⟨(R u121 Z2945 121),Z6717,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,Z4324,(R Z7611 u64 64),Z619⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨Z2454,(R Z6014 u46 46),Z2454,Z2454⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6876,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z758,Z4509,(R (R Z7737 u30 30) u46 46),Z758⟩,⟨Z1799,(R Z5550 u106 106),Z1799,Z1799⟩,⟨Z2672,(R Z6309 u30 30),Z2672,Z2672⟩,⟨Z3425,(R Z7076 u104 104),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7119,(R u1 Z14 1)⟩,⟨Z873,Z4552,Z7774,Z873⟩,⟨(R u4 Z1838 4),Z5575,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z6370,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3722,(R Z7333 u30 30),(R u1 Z176 1)⟩,⟨(R u86 Z1118 86),Z4671,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2041,Z5727,Z2041,Z2041⟩,⟨(R Z2880 u64 64),(R (R Z6553 u30 30) u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R Z7508 u46 46),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5381 u90 90) u106 106),Z1372,Z1372⟩,⟨(R u124 Z2287 124),Z5824,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6781,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4380,(R Z7650 u30 30),(R u78 Z682 78)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5481,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6130 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3259,Z6951,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3583,Z7150,(R u65 Z31 65)⟩,⟨Z958,(R Z4573 u106 106),(R Z7821 u104 104),Z958⟩,⟨(R u117 Z1905 117),(R Z5663 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z6422,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3762,(R Z7388 u46 46),Z228⟩,⟨(R u23 Z1137 23),Z4706,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u57 Z2100 57),(R Z5754 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2910 u104 104),Z6602,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4268 u90 90),(R Z7545 u64 64),(R u79 Z525 79)⟩,⟨(R u32 Z1395 32),(R Z5402 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2382,Z5849,Z2382,Z2382⟩,⟨(R u124 Z3092 124),(R Z6817 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4416,(R (R Z7677 u64 64) u104 104),(R u78 Z698 78)⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨Z2602,Z6182,Z2602,Z2602⟩,⟨Z3331,(R Z6996 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7220,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),Z5682,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6470 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3801,(R Z7440 u46 46),(R Z330 u87 87)⟩,⟨Z1235,(R Z5325 u90 90),Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z5777 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2933 121),(R (R Z6669 u64 64) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4298 u90 90),(R Z7582 u104 104),(R u68 Z574 68)⟩,⟨Z1473,Z5430,Z1473,Z1473⟩,⟨(R u111 (R u79 Z2437 79) 111),Z5974,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6847 u30 30) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4486,(R Z7708 u46 46),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1763 u106 106),Z5535,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,Z6262,Z2649,Z2649⟩,⟨Z3384,(R Z7036 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,(R Z7277 u64 64),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4644,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2000,Z5704,Z2000,Z2000⟩,⟨(R u53 Z2817 53),(R Z6518 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,(R Z7474 u104 104),(R u68 Z372 68)⟩,⟨(R Z1310 u30 30),(R Z5362 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u111 Z2233 111),Z5801,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2953 57),(R Z6730 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4338,(R Z7626 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5460,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6030,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3205,Z6887,Z3205,Z3205⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4514 u106 106),(R (R Z7747 u30 30) u64 64),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1808,Z5554,Z1808,Z1808⟩,⟨(R Z2691 u60 60),Z6318,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3443,(R Z7081 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R Z7129 u30 30),(R u1 Z18 1)⟩,⟨Z888,(R Z4559 u106 106),(R (R Z7786 u64 64) u104 104),Z888⟩,⟨(R u68 Z1859 68),Z5580,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z6379 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R Z7352 u64 64),(R u1 Z186 1)⟩,⟨(R u86 Z1123 86),Z4680,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2046,Z5732,Z2046,Z2046⟩,⟨(R Z2885 u64 64),(R (R Z6565 u30 30) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z450,(R Z3910 u90 90),(R Z7521 u64 64),Z450⟩,⟨Z1376,(R Z5388 u90 90),Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u47 47),Z5830,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 Z3038 121),(R Z6787 u104 104),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4388,(R Z7656 u46 46),(R u78 Z686 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5486,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2560,Z6139,Z2560,Z2560⟩,⟨(R u124 Z3295 124),(R Z6965 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7162 u64 64) u104 104),Z35⟩,⟨(R Z968 u87 87),(R Z4581 u106 106),(R (R Z7829 u46 46) u64 64),(R Z968 u87 87)⟩,⟨(R u117 Z1913 117),(R Z5667 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R Z6434 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3780,Z7399,(R (R Z254 u14 14) u22 22)⟩,⟨(R u23 Z1147 23),Z4716,(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R u121 Z2125 121),(R Z5761 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z6622,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z543,(R (R Z4275 u90 90) u106 106),(R Z7562 u46 46),Z543⟩,⟨(R u32 Z1405 32),(R Z5410 u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u78 Z2389 78),Z5858,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u124 Z3096 124),(R Z6823 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4420,(R (R Z7684 u46 46) u64 64),(R u78 Z702 78)⟩,⟨Z1726,(R Z5522 u106 106),Z1726,Z1726⟩,⟨Z2609,(R Z6210 u104 104),Z2609,Z2609⟩,⟨Z3351,(R Z7005 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R Z7237 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z4614,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z5687,Z1968,Z1968⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6489 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3823,(R Z7448 u30 30),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R Z5333 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z5782 u106 106),Z2209,Z2209⟩,⟨(R u121 Z2937 121),Z6682,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4307 u90 90),(R Z7595 u30 30),(R u68 Z586 68)⟩,⟨Z1496,Z5446,Z1496,Z1496⟩,⟨(R u111 Z2441 111),Z5986,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4493,(R (R Z7722 u64 64) u104 104),(R u79 Z745 79)⟩,⟨Z1771,Z5540,Z1771,Z1771⟩,⟨Z2661,(R Z6278 u46 46),Z2661,Z2661⟩,⟨Z3412,Z7044,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,(R Z7283 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4648,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2020 111),(R Z5710 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6533 u30 30),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R Z7484 u46 46),(R u1 Z389 1)⟩,⟨Z1344,(R Z5366 u90 90),Z1344,Z1344⟩,⟨Z2243,Z5807,Z2243,Z2243⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6740,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4350,Z7635,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1566,(R Z5465 u106 106),Z1566,Z1566⟩,⟨(R u111 Z2484 111),(R Z6077 u104 104),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3209,Z6899,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z799 78),Z4523,(R (R Z7754 u30 30) u104 104),(R u78 Z799 78)⟩,⟨Z1816,Z5559,Z1816,Z1816⟩,⟨Z2696,Z6330,Z2696,Z2696⟩,⟨Z3470,Z7087,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3483,Z7107,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4536,(R (R Z7762 u30 30) u64 64),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z5565,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,Z6350,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z169 68),Z3707,(R Z7306 u64 64),(R u68 Z169 68)⟩,⟨(R u86 Z1108 86),Z4660,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2033,Z5718,Z2033,Z2033⟩,⟨(R u117 Z2843 117),(R Z6541 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,Z7492,(R u65 Z415 65)⟩,⟨Z1358,(R Z5372 u90 90),Z1358,Z1358⟩,⟨(R Z2266 u60 60),Z5816,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3011 57),Z6750,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4366,(R Z7642 u64 64),(R u78 Z634 78)⟩,⟨(R u79 Z1595 79),(R Z5472 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2493,Z6106,Z2493,Z2493⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6931 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3570,(R (R Z7136 u30 30) u64 64),(R u65 Z24 65)⟩,⟨Z917,(R Z4564 u106 106),(R Z7797 u104 104),Z917⟩,⟨(R u53 Z1874 53),Z5654,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z6400 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3738,(R Z7360 u30 30),(R u65 Z206 65)⟩,⟨(R u86 Z1128 86),Z4692,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2055,Z5741,Z2055,Z2055⟩,⟨Z2898,(R Z6577 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z467 78),Z3971,Z7531,(R u78 Z467 78)⟩,⟨Z1388,(R Z5393 u90 90),Z1388,Z1388⟩,⟨(R u111 Z2325 111),Z5839,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u124 Z3084 124),Z6797,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4400,(R Z7663 u46 46),(R u78 Z691 78)⟩,⟨(R u65 Z1689 65),Z5492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2580,(R Z6154 u46 46),Z2580,Z2580⟩,⟨(R u124 Z3307 124),(R Z6976 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z7191,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z4587 u106 106),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u4 Z978 4)⟩,⟨Z1928,Z5673,Z1928,Z1928⟩,⟨(R u117 Z2752 117),(R Z6453 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3791,(R Z7424 u30 30),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1182,Z4731,Z1182,Z1182⟩,⟨Z2145,(R Z5767 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2926 57),(R Z6638 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4286 u90 90),Z7573,(R u4 Z555 4)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5420,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u111 Z2429 111),Z5868,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u124 Z3101 124),Z6831,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4475 u106 106),(R (R Z7693 u30 30) u46 46),(R u79 Z734 79)⟩,⟨Z1739,Z5527,Z1739,Z1739⟩,⟨Z2622,Z6234,Z2622,Z2622⟩,⟨Z3359,(R Z7015 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3645,(R Z7252 u30 30),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),Z4628,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1975,Z5694,Z1975,Z1975⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6494 u30 30),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R Z7457 u46 46),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R (R Z5353 u90 90) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2220 111),Z5790,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2942 121),(R (R Z6700 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z595,(R Z4312 u90 90),(R Z7601 u46 46),Z595⟩,⟨(R u86 Z1535 86),Z5452,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6002,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6870 u46 46) u104 104),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4505,(R Z7734 u30 30),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1789,(R Z5546 u106 106),Z1789,Z1789⟩,⟨Z2667,Z6298,Z2667,Z2667⟩,⟨Z3420,Z7070,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R Z7112 u104 104),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4547,(R Z7770 u104 104),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z5571,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2709 124),(R Z6362 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3716,Z7330,(R u68 Z173 68)⟩,⟨(R u86 Z1115 86),Z4668,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2038,Z5724,Z2038,Z2038⟩,⟨Z2859,(R Z6549 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R Z7502 u30 30),(R u65 Z424 65)⟩,⟨Z1368,(R (R Z5376 u90 90) u106 106),Z1368,Z1368⟩,⟨(R u124 Z2276 124),Z5821,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3015 57),(R Z6763 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4375,(R (R Z7646 u30 30) u104 104),(R u78 Z679 78)⟩,⟨(R u32 Z1612 32),Z5476,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6122,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u111 Z3247 111),Z6938,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7144 u64 64),(R u65 Z28 65)⟩,⟨(R u23 Z930 23),(R Z4569 u106 106),(R (R Z7814 u46 46) u64 64),(R u23 Z930 23)⟩,⟨(R u53 Z1891 53),Z5659,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),Z6414,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3758,(R Z7376 u64 64),(R u65 Z218 65)⟩,⟨(R u23 Z1134 23),Z4701,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u57 Z2089 57),Z5748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2907,Z6584,Z2907,Z2907⟩⟩,⟨⟨(R Z515 u15 15),(R Z4265 u90 90),(R Z7538 u64 64),(R Z515 u15 15)⟩,⟨Z1392,(R Z5398 u90 90),Z1392,Z1392⟩,⟨Z2339,Z5845,Z2339,Z2339⟩,⟨(R u124 Z3089 124),Z6804,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z695 78),Z4413,(R Z7673 u104 104),(R u78 Z695 78)⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,(R Z6168 u64 64),Z2599,Z2599⟩,⟨Z3319,(R Z6991 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7214 u64 64),Z88⟩,⟨(R u4 Z986 4),Z4596,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),Z5678,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),Z6458,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3795,Z7432,(R Z303 u15 15)⟩,⟨(R u86 Z1221 86),(R Z5320 u90 90),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2157 u46 46),(R Z5772 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2930 121),(R Z6654 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4292 u90 90),(R Z7578 u30 30),(R u4 Z563 4)⟩,⟨(R Z1470 u30 30),Z5426,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2433 111),Z5935,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3105,(R Z6840 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4480,(R Z7701 u46 46),(R u111 (R u79 Z738 79) 111)⟩,⟨(R Z1760 u106 106),(R Z5532 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,(R Z6254 u30 30),Z2639,Z2639⟩,⟨Z3376,(R Z7027 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,(R Z7264 u64 64),(R u4 Z157 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z4634,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1984,Z5700,Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R Z6509 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3837,(R Z7468 u104 104),(R u68 Z365 68)⟩,⟨Z1291,(R Z5358 u90 90),Z1291,Z1291⟩,⟨Z2224,Z5797,Z2224,Z2224⟩,⟨Z2946,(R Z6721 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4326,(R Z7617 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),Z5456,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2472,Z6022,Z2472,Z2472⟩,⟨Z3196,(R Z6877 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u32 Z777 32),Z4510,(R Z7739 u30 30),(R u32 Z777 32)⟩,⟨Z1802,Z5551,Z1802,Z1802⟩,⟨Z2673,(R Z6310 u30 30),Z2673,Z2673⟩,⟨Z3427,Z7077,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R Z7124 u46 46),(R u1 Z15 1)⟩,⟨Z879,(R Z4556 u106 106),(R Z7775 u64 64),Z879⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z6374,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3725,(R Z7339 u46 46),(R u1 Z180 1)⟩,⟨(R u86 Z1119 86),Z4672,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2042,Z5728,Z2042,Z2042⟩,⟨(R Z2881 u64 64),(R (R Z6554 u30 30) u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,(R Z7511 u64 64),(R u65 Z431 65)⟩,⟨Z1373,(R Z5382 u90 90),Z1373,Z1373⟩,⟨(R Z2290 u106 106),Z5826,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6783 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4382 u106 106),(R (R Z7651 u30 30) u64 64),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5482,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6134,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u124 Z3291 124),(R Z6953 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R Z7151 u64 64),(R u65 Z32 65)⟩,⟨(R Z964 u87 87),(R Z4574 u106 106),(R (R Z7822 u64 64) u104 104),(R Z964 u87 87)⟩,⟨(R u117 Z1907 117),(R Z5664 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),(R Z6425 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3763,(R Z7391 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u23 Z1141 23),Z4707,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u57 Z2102 57),(R Z5757 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2911 u104 104),(R Z6606 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4270 u90 90),(R (R Z7553 u46 46) u104 104),(R u79 Z531 79)⟩,⟨Z1396,(R Z5403 u90 90),Z1396,Z1396⟩,⟨(R u78 Z2383 78),Z5852,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3093 124),Z6818,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4417,(R Z7678 u46 46),(R u78 Z699 78)⟩,⟨Z1718,Z5505,Z1718,Z1718⟩,⟨Z2606,(R Z6193 u30 30),Z2606,Z2606⟩,⟨Z3337,(R (R Z6997 u30 30) u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3627,(R Z7221 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z4606,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1950 u46 46),Z5683,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2780 117),Z6474,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,Z3803,(R Z7443 u64 64),Z334⟩,⟨(R u57 Z1239 57),(R Z5326 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),(R Z5778 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2934 121),(R (R Z6670 u64 64) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4300 u90 90),Z7586,(R u68 Z577 68)⟩,⟨Z1476,Z5443,Z1476,Z1476⟩,⟨(R u111 Z2438 111),Z5975,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6848,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4488,(R Z7711 u64 64),(R u79 Z742 79)⟩,⟨(R Z1764 u106 106),Z5536,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,Z6266,Z2658,Z2658⟩,⟨Z3385,Z7037,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,(R Z7278 u104 104),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4645,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2001 u47 47),Z5707,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),Z6526,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3854,(R (R Z7475 u46 46) u104 104),(R u68 Z377 68)⟩,⟨(R Z1311 u30 30),(R (R Z5363 u90 90) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨(R u57 Z2954 57),Z6733,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4340,(R (R Z7629 u46 46) u64 64),(R Z624 u14 14)⟩,⟨(R u32 Z1560 32),Z5462,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6042,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3206,(R Z6891 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4516 u106 106),(R Z7749 u30 30),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1813,Z5555,Z1813,Z1813⟩,⟨(R Z2692 u60 60),Z6319,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3445,Z7082,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R (R Z7131 u30 30) u104 104),(R u65 Z20 65)⟩,⟨(R u86 Z891 86),(R Z4560 u106 106),(R Z7787 u46 46),(R u86 Z891 86)⟩,⟨(R u68 Z1860 68),Z5582,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6382,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3732,(R Z7353 u30 30),(R u1 Z187 1)⟩,⟨(R u86 Z1124 86),Z4686,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2047,Z5733,Z2047,Z2047⟩,⟨Z2890,(R (R Z6566 u30 30) u64 64),Z2890,Z2890⟩⟩,⟨⟨Z456,Z3914,(R Z7522 u30 30),Z456⟩,⟨Z1377,(R Z5389 u90 90),Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u47 47),Z5831,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 Z3039 121),Z6791,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4390,(R Z7659 u64 64),(R u78 Z687 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5487,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2572,Z6142,Z2572,Z2572⟩,⟨(R u124 Z3296 124),(R Z6967 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R Z7166 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u87 87),(R Z4582 u106 106),(R Z7832 u64 64),(R Z969 u87 87)⟩,⟨(R u117 Z1914 117),(R Z5668 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6442,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3782,Z7402,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u23 Z1150 23),Z4718,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u121 Z2126 121),(R Z5762 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R Z6626 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R (R Z4276 u90 90) u106 106),(R (R Z7563 u46 46) u64 64),Z546⟩,⟨(R u32 Z1406 32),(R Z5411 u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u78 Z2390 78),Z5859,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3097 124),Z6824,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4470,(R Z7687 u64 64),(R u78 Z703 78)⟩,⟨Z1729,Z5523,Z1729,Z1729⟩,⟨Z2610,Z6214,Z2610,Z2610⟩,⟨Z3352,(R Z7008 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R Z7238 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z4616,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1971 u104 104),Z5689,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2784 117),(R Z6490 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3826,(R (R Z7449 u30 30) u46 46),(R u4 Z341 4)⟩,⟨(R u57 Z1250 57),(R Z5335 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u47 47),(R Z5784 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),(R Z6686 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4308 u90 90),(R (R Z7596 u30 30) u64 64),(R u68 Z587 68)⟩,⟨Z1497,Z5447,Z1497,Z1497⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z5989 u30 30),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6856,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4494,(R Z7728 u46 46),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1777,Z5541,Z1777,Z1777⟩,⟨Z2662,Z6286,Z2662,Z2662⟩,⟨Z3413,Z7048,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,(R Z7286 u64 64),(R u68 Z165 68)⟩,⟨(R u86 Z1103 86),Z4651,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u111 Z2021 111),(R Z5713 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6534 u30 30),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R (R Z7485 u46 46) u64 64),(R u1 Z392 1)⟩,⟨Z1346,(R Z5367 u90 90),Z1346,Z1346⟩,⟨Z2247,Z5809,Z2247,Z2247⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6742 u104 104),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4352,Z7636,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u23 Z1568 23),(R Z5466 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u111 Z2486 111),(R Z6078 u104 104),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3211,(R Z6900 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z811,Z4524,(R (R (R Z7755 u30 30) u46 46) u104 104),Z811⟩,⟨Z1817,Z5560,Z1817,Z1817⟩,⟨(R u124 Z2697 124),(R Z6334 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3471,Z7088,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7108 u30 30),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4538,(R (R Z7764 u30 30) u46 46),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z5567,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,Z6354,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z170 68),Z3710,(R Z7319 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1110 86),Z4665,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2034,Z5719,Z2034,Z2034⟩,⟨(R u117 Z2844 117),(R Z6542 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,Z7493,(R u65 Z418 65)⟩,⟨Z1363,(R (R Z5373 u90 90) u106 106),Z1363,Z1363⟩,⟨(R Z2267 u60 60),Z5817,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3012 57),Z6752,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4368,(R Z7643 u30 30),(R u78 Z635 78)⟩,⟨(R u79 Z1598 79),Z5473,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2506 u104 104),Z6110,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨(R Z3237 u47 47),Z6932,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,Z7137,(R u65 Z25 65)⟩,⟨(R u23 Z922 23),(R Z4566 u106 106),Z7801,(R u23 Z922 23)⟩,⟨(R u53 Z1879 53),Z5655,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z6402,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3739,(R (R Z7361 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u23 Z1130 23),Z4693,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2056,Z5742,Z2056,Z2056⟩,⟨Z2900,(R Z6578 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4254 u90 90),(R Z7533 u104 104),(R (R Z490 u90 90) u106 106)⟩,⟨Z1389,(R Z5395 u90 90),Z1389,Z1389⟩,⟨Z2326,Z5841,Z2326,Z2326⟩,⟨(R u124 Z3085 124),Z6798,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4402,(R Z7666 u64 64),(R u78 Z692 78)⟩,⟨(R u65 Z1692 65),Z5493,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z6162,Z2581,Z2581⟩,⟨(R Z3314 u96 96),(R Z6978 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,(R Z7192 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R Z4588 u106 106),(R (R Z7842 u64 64) u104 104),(R u4 Z980 4)⟩,⟨Z1931,Z5674,Z1931,Z1931⟩,⟨Z2753,(R Z6454 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z281,Z3792,Z7427,Z281⟩,⟨(R u32 (R u23 Z1191 23) 32),Z4732,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2151,(R Z5768 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2927 57),Z6646,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4288 u90 90),(R Z7574 u46 46),(R u4 Z557 4)⟩,⟨Z1447,Z5423,Z1447,Z1447⟩,⟨(R u111 Z2430 111),Z5871,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u124 Z3102 124),Z6837,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4476 u106 106),(R (R Z7696 u30 30) u64 64),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1741,Z5528,Z1741,Z1741⟩,⟨Z2623,Z6246,Z2623,Z2623⟩,⟨Z3372,(R Z7021 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3647,(R (R Z7253 u30 30) u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),Z4629,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1976 u104 104),Z5696,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6498,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3831,(R Z7460 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R Z5354 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2221 111),Z5792,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2943 121),(R Z6710 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,Z4314,(R Z7604 u64 64),Z599⟩,⟨(R u78 Z1536 78),Z5453,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6006 u104 104),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6872 u104 104),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4506,(R (R Z7735 u30 30) u104 104),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1790,(R Z5547 u106 106),Z1790,Z1790⟩,⟨Z2669,Z6302,Z2669,Z2669⟩,⟨Z3422,Z7071,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7114 u46 46),(R u1 Z11 1)⟩,⟨Z859,Z4548,Z7771,Z859⟩,⟨(R u4 Z1836 4),Z5572,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2710 124),Z6366,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3719,(R Z7331 u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1116 86),Z4669,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2039,Z5725,Z2039,Z2039⟩,⟨Z2865,(R Z6550 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R Z7506 u104 104),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z5378 u90 90) u106 106),Z1369,Z1369⟩,⟨(R u124 Z2278 124),Z5822,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3024 u60 60),(R Z6769 u30 30),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u78 Z680 78),Z4376,(R Z7647 u30 30),(R u78 Z680 78)⟩,⟨(R u32 Z1614 32),Z5479,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6126,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u111 Z3256 111),(R Z6940 u104 104),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R Z7146 u104 104),(R u65 Z29 65)⟩,⟨(R u23 Z935 23),(R Z4570 u106 106),(R Z7817 u64 64),(R u23 Z935 23)⟩,⟨(R u117 Z1900 117),Z5661,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),Z6416,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3759,(R Z7382 u64 64),(R u65 Z219 65)⟩,⟨(R u23 Z1135 23),Z4702,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u57 Z2095 57),Z5749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2908 u104 104),(R Z6598 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z517,(R Z4266 u90 90),Z7539,Z517⟩,⟨Z1393,(R Z5399 u90 90),Z1393,Z1393⟩,⟨Z2346,Z5846,Z2346,Z2346⟩,⟨(R u124 Z3090 124),(R Z6805 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4414,(R (R Z7674 u46 46) u104 104),(R u78 Z696 78)⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z6174,Z2600,Z2600⟩,⟨Z3321,(R Z6992 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3617,Z7215,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),Z4600,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1946 u46 46),Z5679,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),Z6462,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z309 79),Z3799,(R Z7433 u64 64),(R u79 Z309 79)⟩,⟨(R u86 Z1224 86),(R Z5321 u90 90),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2158 u46 46),(R Z5773 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z6658 u46 46) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4293 u90 90),Z7579,(R u4 Z564 4)⟩,⟨(R Z1471 u30 30),Z5427,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z5954,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6842 u30 30) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4481,Z7703,(R u79 Z739 79)⟩,⟨Z1761,Z5533,Z1761,Z1761⟩,⟨Z2646,Z6258,Z2646,Z2646⟩,⟨Z3380,(R Z7030 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R Z7271 u64 64),(R u4 Z158 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z4636,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1990,Z5701,Z1990,Z1990⟩,⟨(R u53 Z2809 53),(R Z6510 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3839,Z7469,(R u68 Z366 68)⟩,⟨Z1296,(R Z5359 u90 90),Z1296,Z1296⟩,⟨(R u111 Z2226 111),Z5798,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2951 57),Z6723,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4328,(R (R Z7622 u64 64) u104 104),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5457,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6026 u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3198,(R (R Z6880 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u32 Z778 32),Z4511,(R (R Z7740 u30 30) u64 64),(R u32 Z778 32)⟩,⟨Z1803,Z5552,Z1803,Z1803⟩,⟨Z2678,Z6314,Z2678,Z2678⟩,⟨Z3430,(R Z7078 u46 46),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3536,(R Z7127 u64 64),(R u1 Z16 1)⟩,⟨(R Z885 u22 22),(R Z4557 u106 106),(R Z7781 u64 64),(R Z885 u22 22)⟩,⟨(R u68 Z1853 68),Z5577,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2723 53),(R Z6377 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3726,Z7341,(R u1 Z181 1)⟩,⟨(R u86 Z1120 86),Z4674,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2044,Z5730,Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R Z6561 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,Z3885,(R Z7518 u46 46),Z436⟩,⟨Z1374,(R Z5384 u90 90),Z1374,Z1374⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6784,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4384 u106 106),Z7652,(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5483,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6136,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3292,(R Z6958 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R Z7157 u64 64),(R u65 Z33 65)⟩,⟨(R Z966 u87 87),(R Z4575 u106 106),Z7825,(R Z966 u87 87)⟩,⟨(R u117 Z1909 117),(R Z5665 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),(R Z6426 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3775,(R (R Z7394 u46 46) u64 64),(R Z250 u14 14)⟩,⟨(R u23 Z1143 23),Z4708,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R u121 Z2121 121),(R Z5759 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),Z6610,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z535,(R Z4272 u90 90),(R (R Z7556 u64 64) u104 104),Z535⟩,⟨(R u32 Z1399 32),(R Z5406 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u78 Z2384 78),Z5855,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3094 124),(R Z6819 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4418,Z7680,(R u78 Z700 78)⟩,⟨Z1720,Z5508,Z1720,Z1720⟩,⟨Z2607,Z6202,Z2607,Z2607⟩,⟨Z3339,(R (R Z7000 u30 30) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R Z7226 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),Z4607,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1955,Z5685,Z1955,Z1955⟩,⟨(R u117 Z2781 117),(R Z6478 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3806,(R Z7444 u30 30),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z5328 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z5779 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R (R Z6672 u64 64) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4305 u90 90),(R Z7588 u30 30),(R u68 Z580 68)⟩,⟨Z1485,(R Z5444 u106 106),Z1485,Z1485⟩,⟨(R u111 Z2439 111),Z5978,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6851,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4490,(R Z7717 u64 64),(R u79 Z743 79)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨Z2659,(R Z6270 u104 104),Z2659,Z2659⟩,⟨Z3386,Z7038,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R (R Z7279 u46 46) u104 104),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4646,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2003 u47 47),(R Z5708 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6530 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3855,(R (R Z7478 u64 64) u104 104),(R Z384 u104 104)⟩,⟨(R Z1313 u30 30),(R Z5364 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2239,Z5805,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6734,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4344,(R Z7632 u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5463,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u111 Z2481 111),(R Z6061 u30 30),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3207,Z6893,Z3207,Z3207⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4520,(R (R Z7750 u30 30) u46 46),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨Z2693,Z6322,Z2693,Z2693⟩,⟨Z3446,(R Z7085 u30 30),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z7132 u30 30),(R u65 Z21 65)⟩,⟨(R u86 Z897 86),(R Z4561 u106 106),(R Z7790 u64 64),(R u86 Z897 86)⟩,⟨(R u68 Z1864 68),Z5583,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R Z6386 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3733,(R (R Z7356 u30 30) u104 104),(R u1 Z192 1)⟩,⟨(R u86 Z1125 86),Z4688,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2050,Z5734,Z2050,Z2050⟩,⟨Z2892,(R (R Z6567 u30 30) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z461 u14 14),Z3958,(R (R Z7525 u30 30) u104 104),(R Z461 u14 14)⟩,⟨Z1381,(R Z5390 u90 90),Z1381,Z1381⟩,⟨(R Z2320 u46 46),Z5833,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3040 121),(R Z6792 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4392,Z7660,(R u78 Z688 78)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨Z2573,(R Z6145 u104 104),Z2573,Z2573⟩,⟨(R u124 Z3301 124),(R Z6970 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R (R Z7169 u46 46) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4584 u106 106),(R (R Z7833 u46 46) u104 104),Z970⟩,⟨(R u117 Z1917 117),(R Z5670 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R Z6446 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3786,(R Z7410 u64 64),(R u78 Z263 78)⟩,⟨(R u23 Z1151 23),Z4720,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u121 Z2128 121),(R Z5763 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z6628 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4278 u90 90),Z7567,(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),(R Z5413 u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u78 Z2394 78),Z5862,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3098 124),(R Z6825 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z704 78),Z4472,(R Z7688 u30 30),(R u78 Z704 78)⟩,⟨Z1734,Z5524,Z1734,Z1734⟩,⟨Z2611,(R Z6218 u46 46),Z2611,Z2611⟩,⟨Z3353,Z7009,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3639,(R Z7242 u104 104),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),Z4620,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1972 u104 104),Z5691,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2785 117),(R Z6491 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3827,(R (R Z7452 u30 30) u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1251 57),(R Z5338 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u47 47),(R Z5785 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2939 121),(R Z6688 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4309 u90 90),Z7597,(R u68 Z589 68)⟩,⟨Z1498,Z5448,Z1498,Z1498⟩,⟨(R u111 (R u79 Z2443 79) 111),Z5994,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3158,(R Z6859 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4496,(R (R Z7729 u46 46) u64 64),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1782,(R Z5542 u106 106),Z1782,Z1782⟩,⟨Z2663,(R Z6290 u64 64),Z2663,Z2663⟩,⟨Z3415,(R Z7052 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,(R (R Z7289 u46 46) u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1104 86),Z4652,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2022,(R Z5715 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2833 117),(R Z6537 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3873,(R Z7488 u64 64),(R u1 Z396 1)⟩,⟨Z1347,(R Z5368 u90 90),Z1347,Z1347⟩,⟨Z2249,Z5810,Z2249,Z2249⟩,⟨(R u121 Z2977 121),(R Z6744 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4356,(R Z7637 u104 104),(R u78 Z631 78)⟩,⟨(R u23 Z1571 23),(R Z5467 u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u111 Z2487 111),(R Z6086 u46 46),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6907 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4526,(R (R (R Z7758 u30 30) u64 64) u104 104),(R u1 Z814 1)⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨Z2698,Z6342,Z2698,Z2698⟩,⟨Z3472,Z7093,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7109,(R u1 Z8 1)⟩,⟨(R u65 Z845 65),Z4540,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z5568,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2706 124),Z6358,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3712,Z7320,(R u68 Z171 68)⟩,⟨(R u86 Z1113 86),Z4666,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2035,Z5721,Z2035,Z2035⟩,⟨(R u117 Z2846 117),(R (R Z6545 u30 30) u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,Z7494,(R u65 Z421 65)⟩,⟨Z1364,(R (R Z5374 u90 90) u106 106),Z1364,Z1364⟩,⟨(R Z2268 u60 60),Z5818,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3013 57),(R Z6754 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4373,(R Z7644 u30 30),(R u79 Z639 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5474,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2507,Z6114,Z2507,Z2507⟩,⟨(R u111 Z3243 111),Z6934,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7141 u46 46),(R u65 Z26 65)⟩,⟨(R u23 Z924 23),(R Z4567 u106 106),(R (R Z7804 u46 46) u104 104),(R u23 Z924 23)⟩,⟨(R u53 Z1885 53),Z5656,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z6409 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3741,(R Z7369 u64 64),(R u65 Z213 65)⟩,⟨(R u23 Z1131 23),Z4695,(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨Z2903,(R Z6580 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z493,(R Z4256 u90 90),Z7534,Z493⟩,⟨Z1390,(R Z5396 u90 90),Z1390,Z1390⟩,⟨(R u111 Z2332 111),Z5842,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 Z3086 124),Z6799,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4406,Z7668,(R u78 Z693 78)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,Z6163,Z2582,Z2582⟩,⟨Z3317,(R Z6981 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3614,Z7197,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z4591,(R (R Z7845 u46 46) u64 64),(R u4 Z982 4)⟩,⟨Z1936,Z5675,Z1936,Z1936⟩,⟨(R u53 Z2754 53),(R Z6455 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u23 Z291 23),Z3793,(R Z7428 u104 104),(R u23 Z291 23)⟩,⟨(R u32 Z1200 32),(R Z5315 u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2152,(R Z5769 u106 106),Z2152,Z2152⟩,⟨(R u57 Z2928 57),(R Z6650 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4290 u90 90),Z7576,(R u4 Z560 4)⟩,⟨(R Z1468 u30 30),Z5424,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z5914 u30 30),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u124 Z3103 124),(R Z6838 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4477,Z7697,(R u79 Z736 79)⟩,⟨Z1744,Z5530,Z1744,Z1744⟩,⟨Z2634,Z6250,Z2634,Z2634⟩,⟨Z3373,(R (R Z7023 u46 46) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,(R (R Z7256 u30 30) u64 64),(R u4 Z155 4)⟩,⟨Z1023,Z4630,Z1023,Z1023⟩,⟨Z1977,Z5697,Z1977,Z1977⟩,⟨Z2806,Z6500,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z3833,(R Z7464 u46 46),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2222 111),Z5794,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2944 121),Z6716,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4316,Z7605,Z618⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5454 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u111 Z2448 111),Z6010,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6873 u64 64) u104 104),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z752 79),Z4508,(R Z7736 u30 30),(R u79 Z752 79)⟩,⟨Z1797,(R Z5549 u106 106),Z1797,Z1797⟩,⟨Z2670,Z6306,Z2670,Z2670⟩,⟨Z3424,Z7074,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7117 u64 64),(R u1 Z12 1)⟩,⟨Z864,Z4550,(R Z7772 u46 46),Z864⟩,⟨(R u4 Z1837 4),Z5573,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,Z6368,Z2715,Z2715⟩⟩,⟨⟨Z175,Z3721,Z7332,Z175⟩,⟨(R u86 Z1117 86),Z4670,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2040,Z5726,Z2040,Z2040⟩,⟨Z2878,(R Z6552 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z3882,Z7507,(R u65 Z428 65)⟩,⟨Z1370,(R (R Z5380 u90 90) u106 106),Z1370,Z1370⟩,⟨(R u124 Z2285 124),Z5823,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6779,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4378,(R (R Z7648 u30 30) u46 46),(R u78 Z681 78)⟩,⟨(R u32 Z1623 32),Z5480,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6129 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u111 Z3257 111),(R Z6945 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,Z7147,(R u65 Z30 65)⟩,⟨Z941,(R Z4572 u106 106),(R Z7818 u104 104),Z941⟩,⟨(R u117 Z1903 117),Z5662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6418,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3760,(R (R Z7387 u64 64) u104 104),Z225⟩,⟨(R u23 Z1136 23),Z4704,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R u57 Z2099 57),Z5752,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2909 u104 104),(R Z6600 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4267 u90 90),Z7544,(R Z518 u15 15)⟩,⟨Z1394,(R Z5401 u90 90),Z1394,Z1394⟩,⟨(R u78 Z2378 78),Z5848,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3091 124),(R Z6808 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4415,(R Z7676 u104 104),(R u78 Z697 78)⟩,⟨Z1706,Z5502,Z1706,Z1706⟩,⟨Z2601,Z6178,Z2601,Z2601⟩,⟨Z3323,(R (R Z6995 u30 30) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3619,(R Z7217 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),Z4602,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1948 u46 46),Z5680,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6469 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3800,(R Z7438 u104 104),(R u79 Z322 79)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5323 u90 90),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2159 u46 46),(R Z5775 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6666 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4296 u90 90),Z7580,(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),Z5429,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5970,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4484,(R Z7704 u64 64),(R u111 (R u79 Z740 79) 111)⟩,⟨(R Z1762 u106 106),Z5534,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2647,Z6260,Z2647,Z2647⟩,⟨Z3382,(R (R Z7033 u46 46) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3680,(R Z7272 u104 104),(R u68 Z159 68)⟩,⟨(R u53 Z1041 53),Z4642,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1998 u47 47),Z5703,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6514,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3840,(R Z7473 u64 64),(R u68 Z371 68)⟩,⟨Z1302,(R Z5361 u90 90),Z1302,Z1302⟩,⟨Z2230,Z5800,Z2230,Z2230⟩,⟨(R u57 Z2952 57),(R Z6725 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4336,Z7625,(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),Z5458,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6028 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3200,(R Z6883 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4512,(R (R Z7744 u30 30) u46 46),(R (R Z780 u14 14) u15 15)⟩,⟨Z1805,Z5553,Z1805,Z1805⟩,⟨(R Z2690 u60 60),Z6316,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3441,Z7080,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3538,(R Z7128 u30 30),(R u1 Z17 1)⟩,⟨(R Z887 u22 22),(R Z4558 u106 106),(R (R Z7783 u46 46) u104 104),(R Z887 u22 22)⟩,⟨(R u68 Z1854 68),Z5579,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),(R Z6378 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3727,(R Z7342 u64 64),(R u1 Z182 1)⟩,⟨(R u86 Z1122 86),Z4676,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2045,Z5731,Z2045,Z2045⟩,⟨(R Z2884 u64 64),(R Z6562 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z440,Z3886,Z7520,Z440⟩,⟨Z1375,(R Z5386 u90 90),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u47 47),Z5828,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 Z3036 121),Z6785,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4386,(R Z7654 u104 104),(R u78 Z685 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5484,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6138,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3293,(R Z6961 u30 30),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3587,(R (R Z7159 u46 46) u104 104),(R u65 Z34 65)⟩,⟨Z967,(R Z4576 u106 106),(R Z7826 u64 64),Z967⟩,⟨(R u117 Z1911 117),(R Z5666 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6430,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3778,(R Z7397 u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨(R u23 Z1146 23),Z4714,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u121 Z2123 121),(R Z5760 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R Z6614 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4274 u90 90) u106 106),Z7559,(R u79 Z538 79)⟩,⟨(R u32 Z1400 32),(R Z5407 u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2388,Z5856,Z2388,Z2388⟩,⟨(R u124 Z3095 124),Z6821,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4419,(R Z7681 u64 64),(R u78 Z701 78)⟩,⟨Z1724,Z5521,Z1724,Z1724⟩,⟨Z2608,Z6206,Z2608,Z2608⟩,⟨Z3341,(R Z7003 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R Z7228 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z4608,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1967,Z5686,Z1967,Z1967⟩,⟨(R u117 Z2782 117),Z6486,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3808,(R (R Z7447 u30 30) u104 104),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),(R (R Z5330 u90 90) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R Z5781 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z6674 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4306 u90 90),(R (R Z7591 u30 30) u104 104),(R u68 Z581 68)⟩,⟨Z1495,Z5445,Z1495,Z1495⟩,⟨(R u111 (R u79 Z2440 79) 111),Z5982,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4492,(R (R Z7719 u46 46) u104 104),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1770,Z5538,Z1770,Z1770⟩,⟨Z2660,Z6274,Z2660,Z2660⟩,⟨Z3390,Z7042,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,(R (R Z7282 u64 64) u104 104),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4647,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2014 111),(R Z5709 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2820 53),(R Z6532 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,Z3861,(R Z7482 u64 64),Z387⟩,⟨Z1341,(R Z5365 u90 90),Z1341,Z1341⟩,⟨Z2242,Z5806,Z2242,Z2242⟩,⟨(R u57 Z2956 57),Z6736,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4346,(R Z7633 u30 30),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u23 Z1564 23),(R Z5464 u106 106),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u111 Z2483 111),Z6070,(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3208,(R Z6895 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z797 78),Z4521,(R (R Z7753 u30 30) u64 64),(R u78 Z797 78)⟩,⟨Z1815,Z5558,Z1815,Z1815⟩,⟨(R u124 Z2694 124),(R Z6326 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3469,Z7086,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R (R Z7133 u30 30) u46 46),(R u65 Z22 65)⟩,⟨(R u86 Z903 86),(R Z4562 u106 106),(R (R Z7793 u46 46) u64 64),(R u86 Z903 86)⟩,⟨(R Z1865 u104 104),Z5586,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2729 53),Z6394,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3735,(R Z7357 u30 30),(R u1 Z193 1)⟩,⟨(R u86 Z1126 86),Z4690,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2052,Z5736,Z2052,Z2052⟩,⟨Z2894,(R (R Z6568 u30 30) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z462 u14 14),Z3967,(R (R Z7527 u30 30) u46 46),(R Z462 u14 14)⟩,⟨Z1384,(R Z5391 u90 90),Z1384,Z1384⟩,⟨(R u111 Z2322 111),Z5834,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u121 Z3041 121),Z6793,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4396,(R Z7661 u104 104),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),Z5489,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6146 u104 104),Z2576,Z2576⟩,⟨(R u124 Z3302 124),Z6971,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R Z7172 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4585 u106 106),(R Z7835 u104 104),(R u4 Z973 4)⟩,⟨Z1924,(R Z5671 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2749 117),(R Z6448 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3787,Z7412,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u23 Z1153 23),Z4729,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2131 u106 106),(R Z5764 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2921 57),(R Z6630 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4280 u90 90),(R Z7568 u30 30),(R u4 Z551 4)⟩,⟨(R u124 Z1429 124),(R Z5414 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2395 u106 106),Z5864,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u124 Z3099 124),(R Z6828 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4473 u106 106),(R (R Z7691 u30 30) u104 104),(R u79 Z732 79)⟩,⟨Z1735,Z5525,Z1735,Z1735⟩,⟨Z2613,(R Z6230 u64 64),Z2613,Z2613⟩,⟨Z3355,(R Z7010 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3641,(R Z7247 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1012 68),Z4624,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1973 u104 104),Z5692,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6492 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3828,Z7453,(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),(R Z5339 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2215 u47 47),(R Z5788 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2940 121),(R Z6694 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4310 u90 90),Z7598,(R u68 Z590 68)⟩,⟨Z1499,Z5449,Z1499,Z1499⟩,⟨(R u111 Z2444 111),Z5998,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6862 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4498,(R Z7732 u64 64),(R u79 Z748 79)⟩,⟨Z1787,(R Z5543 u106 106),Z1787,Z1787⟩,⟨Z2665,(R Z6292 u64 64),Z2665,Z2665⟩,⟨Z3417,(R Z7058 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,(R Z7292 u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1105 86),Z4656,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2026 u104 104),(R Z5716 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2834 117),(R Z6538 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3874,Z7489,(R u1 Z398 1)⟩,⟨Z1349,(R Z5369 u90 90),Z1349,Z1349⟩,⟨Z2253,Z5812,Z2253,Z2253⟩,⟨Z2999,Z6746,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z632 78),Z4362,(R Z7639 u46 46),(R u78 Z632 78)⟩,⟨(R u79 Z1591 79),(R Z5469 u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2490 111),(R Z6098 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R Z3233 u64 64),(R Z6916 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4528,(R (R Z7759 u30 30) u46 46),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),Z5562,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2700 124),(R Z6346 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3475,(R Z7094 u64 64),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39178 ok39178)
