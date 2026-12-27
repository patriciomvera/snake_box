import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s22322 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9060712544) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 138001461280800) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 107764756545562) (lf 114912858267791) (lf 114912858267791)) (lf 16577798361)) (node (node (lf 1138699) (lf 100067638165556) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 124809066823768) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 122058408509478) (lf 1777753) (lf 1777753)) (lf 3359007)) (node (node (lf 10182836929063844724740) (lf 126457662455886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1414197357163397146) (lf 7231799294908138962958) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 108203214782563847118798918) (lf 3391835)) (node (node (lf 794657) (lf 1022405085873045518) (lf 794657) (lf 794657)) (node (lf 7047028807) (lf 104463671181334) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 927840484519739399))) (node (node (node (lf 1597575) (lf 12214255660) (lf 1597575) (lf 1597575)) (node (lf 11068262641749675245580) (lf 1022431475628900388) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412365) (lf 846773497706709024) (lf 53331750412365) (lf 53331750412365)) (lf 1007707)) (node (node (lf 13758505101) (lf 1026919679409291316) (lf 13758505101) (lf 13758505101)) (node (lf 101716973625493) (lf 1044959921408114758) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439179) (lf 122058542809136) (lf 121510733439179) (lf 121510733439179)) (lf 3359023)) (node (node (lf 1253401) (lf 15435874400) (lf 1253401) (lf 1253401)) (node (lf 12819316910) (lf 6493974567954688507918) (lf 12819316910) (lf 12819316910)) (lf 15638257893) (lf 3309929)) (node (node (lf 88253503491431971867082756) (lf 1022408384810631188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 7969714098252183502870) (lf 15638143177) (lf 15638143177)) (lf 1071986469257216176) (lf 12214902838))) (node (node (node (lf 1105927) (lf 1026938369496236076) (lf 1105927) (lf 1105927)) (node (lf 105015105904807) (lf 124807187660848) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698602707) (lf 7674728328156437577760) (lf 14698602707) (lf 14698602707)) (lf 3260675)) (node (node (lf 3288473615) (lf 963870384137617462) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957927) (lf 7674512144379207122956) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967062742) (lf 122060287737944) (lf 14967062742) (lf 14967062742)) (lf 3522875)) (node (node (lf 12416393365) (lf 1035947769384976474) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 122058542530574) (lf 1613893) (lf 1613893)) (lf 109412288176133264657432618) (lf 3473789)) (node (node (lf 88859811084653856798556166) (lf 1022407285433204758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 936853186164686870) (lf 14698504331) (lf 14698504331)) (lf 2023651) (lf 112156629106695))) (node (node (node (lf 79791760605869320014184452) (lf 8486430111093989425198) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702697) (lf 1022438074040942648) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 846777896021721124) (lf 135804250415303) (lf 135804250415303)) (lf 3260685)) (node (node (lf 14027071633) (lf 1026922976333529146) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 104466222252044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859747) (lf 999920076709396548) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 14832279693) (lf 1022408384273760268) (lf 14832279693) (lf 14832279693)) (node (lf 98531217785703672605851654) (lf 855771900062990356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389501029) (lf 125351036813319)) (node (node (lf 3288670247) (lf 124806918242330) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 103364830691354) (lf 114912724033677) (lf 114912724033677)) (lf 16443547829) (lf 15301910628)))) (node (node (node (node (lf 155659) (lf 125352782102535) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1022435873407041568) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 118760007204890) (lf 113813078204559) (lf 113813078204559)) (lf 2007257)) (node (node (lf 9597722763) (lf 113261777895476) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 138004280098920) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346862616) (lf 999913477626265638) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3260709)) (node (node (lf 810731505810817156) (lf 113258019946574) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648939) (lf 8117243010447808053262) (lf 103916399648939) (lf 103916399648939)) (lf 135805324288167) (lf 3375457)) (node (node (lf 2617548835) (lf 1022424877082640398) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 990874387567820822) (lf 5973352521) (lf 5973352521)) (lf 1958097) (lf 981883680853491719))) (node (node (node (lf 1335443) (lf 13690830892) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 1022413883576811558) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 855785095008026656) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 68727329366109)) (node (node (lf 81605370723237347941498886) (lf 98964503232564) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6936804533563976614036) (lf 1044959922079203408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126020867820241098) (lf 999913478834225208) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3424565)) (node (node (lf 5972893719) (lf 15301853284) (lf 5972893719) (lf 5972893719)) (node (lf 21475295264) (lf 7305631307199385174030) (lf 21475295264) (lf 21475295264)) (lf 1908965) (lf 3457387)) (node (node (lf 99517145063587) (lf 124807321649172) (lf 99517145063587) (lf 99517145063587)) (node (lf 5167996995) (lf 7674584207470803320854) (lf 5167996995) (lf 5167996995)) (lf 974947) (lf 100064484622390))) (node (node (node (lf 581639) (lf 8322285612) (lf 581639) (lf 581639)) (node (lf 131403384938639) (lf 1022425978875985968) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 999907979665391648) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 5435957261) (lf 112162668904506) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 999881590043754508) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332555800609) (lf 122059079794758) (lf 53332555800609) (lf 53332555800609)) (lf 3522881)) (node (node (lf 14564139161) (lf 126452293746784) (lf 14564139161) (lf 14564139161)) (node (lf 11953940559313576148996) (lf 999913476015652878) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1941707) (lf 3383707)) (node (node (lf 100617059377319) (lf 124807187447830) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 999906879482658838) (lf 44535388872717) (lf 44535388872717)) (lf 2056403) (lf 112159246762060))) (node (node (node (lf 1646727) (lf 11677728814) (lf 1646727) (lf 1646727)) (node (lf 3691421747) (lf 15235268796) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 122058408493092) (lf 122609976631447) (lf 122609976631447)) (lf 3178773)) (node (node (lf 1812111379) (lf 113263388508236) (lf 1812111379) (lf 1812111379)) (node (lf 3825639449) (lf 999906878811570188) (lf 3825639449) (lf 3825639449)) (node (lf 107598678076773038304280612) (lf 999917877820325958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244369)) (node (node (lf 120957017686156) (lf 124807321583628) (lf 120957017686156) (lf 120957017686156)) (node (lf 127007486189767) (lf 999887088138846228) (lf 127007486189767) (lf 127007486189767)) (lf 7315497005) (lf 9060712492)) (node (node (lf 3825541157) (lf 124808529051674) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 936836688792256538) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986798679) (lf 15436144742)))) (node (node (node (node (lf 548899) (lf 126452293746695) (lf 548899) (lf 548899)) (node (lf 3959775267) (lf 1044959918857977888) (lf 3959775267) (lf 3959775267)) (node (lf 131406606491791) (lf 122060555386906) (lf 131406606491791) (lf 131406606491791)) (lf 16443449529)) (node (node (lf 13624270987) (lf 12080611380) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447603) (lf 1022438074846249028) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 104466222546992) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 84023517546404981246148614) (lf 125358687682646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004373065261226) (lf 104463134310414) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 9076870068535266394278) (lf 3375461)) (node (node (lf 12013838499) (lf 1022435872199081998) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 6125039690877872898070) (lf 14027399367) (lf 14027399367)) (lf 15906709681) (lf 98964972994612))) (node (node (node (lf 106501) (lf 14362001452) (lf 106501) (lf 106501)) (node (lf 11142328842871013457934) (lf 1022424878693253158) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14027448521) (lf 122058408460320) (lf 14027448521) (lf 14027448521)) (lf 1711436586065690716)) (node (node (lf 783705509597364358) (lf 927841587118587958) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 1044959922616074328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057755) (lf 108864403374150) (lf 68725987057755) (lf 68725987057755)) (lf 3424567)) (node (node (lf 3825475609) (lf 117656066457686) (lf 3825475609) (lf 3825475609)) (node (lf 4765294659) (lf 8560009904213916385294) (lf 4765294659) (lf 4765294659)) (lf 909421) (lf 3252619)) (node (node (lf 1026913085091496068) (lf 1022431474555158548) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893214411) (lf 999890386807996438) (lf 13893214411) (lf 13893214411)) (lf 679987) (lf 12483354682))) (node (node (node (lf 1630343) (lf 126452293746732) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 124809469362224) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788998) (lf 999917875270189088) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211529)) (node (node (lf 9731956877) (lf 117660227125306) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322663) (lf 6493974566855176880140) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401323032608) (lf 990910678028746840) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227973)) (node (node (lf 10404369013426299748362) (lf 125352782299236) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8412634141899923931268) (lf 6051207677487115059220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958091) (lf 3506559)) (node (node (lf 127005875364007) (lf 1022438071759241238) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 999913476552523798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1728691) (lf 1035941173053407310))) (node (node (node (lf 1646725) (lf 981880384600621102) (lf 1646725) (lf 1646725)) (node (lf 3959840787) (lf 124809066807384) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068439) (lf 1044957170347343908) (lf 135804653068439) (lf 135804653068439)) (lf 3293461)) (node (node (lf 12013707411) (lf 125358016593996) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 1044957168736731148) (lf 12416639145) (lf 12416639145)) (node (lf 134705812644005) (lf 999920077514702928) (lf 134705812644005) (lf 134705812644005)) (lf 3473751)) (node (node (lf 2214813711) (lf 1022435872064864268) (lf 2214813711) (lf 2214813711)) (node (lf 8486430125394151096454) (lf 8117396136133673811988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735143) (lf 837765197262700590)) (node (node (lf 7046897705) (lf 16846143514) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 792723697592205338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023639) (lf 1106044)))) (node (node (node (node (lf 1597573) (lf 918833285130780716) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 124807187562532) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 855774099891585056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15638143161)) (node (node (lf 9887652990688889487364) (lf 8486484157588052852788) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996995733) (lf 1022431477910601798) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584816600607743361050) (lf 972880885416919088) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375405)) (node (node (lf 963853893275631750) (lf 126458467762266) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685099188) (lf 990869989521309710) (lf 12685099188) (lf 12685099188)) (lf 1908841) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 1022399588717477908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 855771900197208086) (lf 14564270277) (lf 14564270277)) (lf 1908945) (lf 918834388602028086))) (node (node (node (lf 1155205) (lf 15435874348) (lf 1155205) (lf 1155205)) (node (lf 97318524477583) (lf 1022438072832983078) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 972881983854805024) (lf 941365585509941392) (lf 941365585509941392)) (lf 210015244730486)) (node (node (lf 927837190347636870) (lf 12214599734) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11437512781245968695334) (lf 138004280361064) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14832845004) (lf 127556101046376) (lf 14832845004) (lf 14832845004)) (lf 3359035)) (node (node (lf 10805780631) (lf 119855089713242) (lf 10805780631) (lf 10805780631)) (node (lf 13624729795) (lf 7674638246268285353998) (lf 13624729795) (lf 13624729795)) (lf 909387) (lf 3375485)) (node (node (lf 1368103) (lf 138003608666132) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 999900282412793878) (lf 13893198019) (lf 13893198019)) (lf 2007267) (lf 102263037575175))) (node (node (node (lf 335889) (lf 102266258800686) (lf 335889) (lf 335889)) (node (lf 3288719405) (lf 1022424879901212728) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748119) (lf 8560036937906308562980) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 10805715085) (lf 126456320278586) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 999890386136907788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843875) (lf 7969930296323065118788) (lf 843875) (lf 843875)) (lf 3211591)) (node (node (lf 12684894349) (lf 1022399588180606988) (lf 12684894349) (lf 12684894349)) (node (lf 1630279) (lf 8559964871516177481748) (lf 1630279) (lf 1630279)) (lf 2056395) (lf 112155286667271)) (node (node (lf 8486322024707362447494) (lf 124805307432986) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 1044957169407819798) (lf 114912724082829) (lf 114912724082829)) (lf 8389566517) (lf 113258758389838))) (node (node (node (lf 1384601) (lf 1026916381008625710) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 124807724646468) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8560081975002093977638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277079)) (node (node (lf 945853788350218387) (lf 981896877409255500) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 833265998702641304) (lf 6124994650483552600078) (lf 833265998702641304) (lf 833265998702641304)) (lf 9003074085041039229092) (lf 3277145)) (node (node (lf 157232310435854) (lf 1044959917515800588) (lf 157232310435854) (lf 157232310435854)) (node (lf 1646665) (lf 999917874464882708) (lf 1646665) (lf 1646665)) (lf 7449731119) (lf 1035923580867362862)) (node (node (lf 15637749927) (lf 1022413883174158368) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551566) (lf 104465416192026) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16577650871) (lf 1106046))))) (node (node (node (node (node (lf 155655) (lf 8926511200) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 1022424878290599968) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 127555966140442) (lf 122609573945487) (lf 122609573945487)) (lf 16577798329)) (node (node (lf 1006739467) (lf 819754096549871668) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 138003206357080) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438467608) (lf 122058542727206) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3408159)) (node (node (lf 1243022086067363844) (lf 13825441870) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11585104749883086422042) (lf 7305586271203111387150) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 108203214782563847118798886) (lf 3490139)) (node (node (lf 6509830169) (lf 1022408384407977998) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 882787994900316182) (lf 5436416069) (lf 5436416069)) (lf 16040911023) (lf 927840488345157684))) (node (node (node (lf 1204363) (lf 100063880069164) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 1022435873675477028) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750395977) (lf 855780696961450016) (lf 53331750395977) (lf 53331750395977)) (lf 1007675)) (node (node (lf 918813498284261508) (lf 1026919679543509044) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025317) (lf 1022435876628267088) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675210) (lf 999913478297354288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457327)) (node (node (lf 1677910037) (lf 1015904) (lf 1677910037) (lf 1677910037)) (node (lf 12819284142) (lf 846764700405596174) (lf 12819284142) (lf 12819284142)) (lf 15638257893) (lf 3342697)) (node (node (lf 88255274378863047984037892) (lf 1022413882368851988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769540) (lf 8117288050842128351254) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 974965) (lf 981884783385329718))) (node (node (node (lf 122887) (lf 1035947767908483116) (lf 122887) (lf 122887)) (node (lf 96218744414351) (lf 138001327194160) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 7969876233336327274528) (lf 14430134467) (lf 14430134467)) (lf 3293443)) (node (node (lf 5435957263) (lf 981884782647132214) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957911) (lf 999880490532110348) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967062734) (lf 122060556173404) (lf 14967062734) (lf 14967062734)) (lf 3350935)) (node (node (lf 14563877013) (lf 119855224160346) (lf 14563877013) (lf 14563877013)) (node (lf 55530505183301) (lf 7674728318260832927758) (lf 55530505183301) (lf 55530505183301)) (lf 1958125) (lf 3506557)) (node (node (lf 88859811120682653817520134) (lf 1022408384944848918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 972881983183716374) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 1026932871938015239))) (node (node (node (lf 1106053) (lf 927837189072076846) (lf 1106053) (lf 1106053)) (node (lf 11879702673) (lf 124809469427768) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 8117396144929766834212) (lf 119311441649815) (lf 119311441649815)) (lf 3326221)) (node (node (lf 14027202705) (lf 102262903668794) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 122058408296460) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 7969930297422576746566) (lf 1876069) (lf 1876069)) (lf 3408207)) (node (node (lf 14832607381) (lf 1022413881831981068) (lf 14832607381) (lf 14832607381)) (node (lf 98531217821732469624815622) (lf 7674566191972782178324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315693613) (lf 126452897726508)) (node (node (lf 3825541159) (lf 15235252250) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 104464342319130) (lf 121510062301325) (lf 121510062301325)) (lf 8523800679) (lf 15301640199)))) (node (node (node (node (lf 548875) (lf 125353386295396) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 1022438072430329888) (lf 3154485291) (lf 3154485291)) (node (lf 122609439694991) (lf 14899724314) (lf 122609439694991) (lf 122609439694991)) (lf 2007225)) (node (node (lf 11476770955) (lf 119858847760436) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741530148) (lf 1022425980218163268) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384969) (lf 999917875672842278) (lf 14564384969) (lf 14564384969)) (lf 3309861)) (node (node (lf 1237015) (lf 113258154164302) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 999881590177972238) (lf 105015911276715) (lf 105015911276715)) (lf 128108608413863) (lf 3408225)) (node (node (lf 2886000675) (lf 1022425976594284558) (lf 2886000675) (lf 2886000675)) (node (lf 7047094345) (lf 122055857225750) (lf 7047094345) (lf 7047094345)) (lf 1958065) (lf 98965106982964))) (node (node (node (lf 1597587) (lf 13825065004) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 1022418281623388198) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 8117396142730743578656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 14020088513050675347548)) (node (node (lf 113809185431691) (lf 7600896327959819272246) (lf 113809185431691) (lf 113809185431691)) (node (lf 9002857885867424759972) (lf 1022438076188426328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331868874) (lf 999917876880801848) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3473717)) (node (node (lf 2214797333) (lf 15436054630) (lf 2214797333) (lf 2214797333)) (node (lf 21475229728) (lf 7674566188674247294990) (lf 21475229728) (lf 21475229728)) (lf 15638241481) (lf 3285391)) (node (node (lf 125906229436579) (lf 138001461182484) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107537483) (lf 7969732112650693017622) (lf 6107537483) (lf 6107537483)) (lf 974931) (lf 100064618840118))) (node (node (node (lf 1171591) (lf 8456503340) (lf 1171591) (lf 1171591)) (node (lf 131404458745999) (lf 1022431476434206768) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380672499858) (lf 7969930276531855818784) (lf 981902380672499858) (lf 981902380672499858)) (lf 3547567)) (node (node (lf 3288604689) (lf 113262180548666) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 720652908340920332) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555735073) (lf 972891881472720976) (lf 53332555735073) (lf 53332555735073)) (lf 3547567)) (node (node (lf 6107389979) (lf 8456732768) (lf 6107389979) (lf 6107389979)) (node (lf 125907840311491) (lf 999917874062229518) (lf 125907840311491) (lf 125907840311491)) (lf 1941675) (lf 3408255)) (node (node (lf 100617059360931) (lf 1022424877619511318) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140365) (lf 8560172038198548529174) (lf 51132727140365) (lf 51132727140365)) (lf 2056371) (lf 13825531982))) (node (node (node (lf 1187973) (lf 11677958190) (lf 1187973) (lf 1187973)) (node (lf 3959857203) (lf 124807724630084) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 122058542710820) (lf 118211661586583) (lf 118211661586583)) (lf 3195157)) (node (node (lf 1812127763) (lf 117661435084876) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 999907978323214348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076771388835266596) (lf 999920076843614278) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 120958896832660) (lf 1022424876948422668) (lf 120958896832660) (lf 120958896832660)) (node (lf 118211393151171) (lf 7231862348601457147924) (lf 118211393151171) (lf 118211393151171)) (lf 1941733) (lf 8926511148)) (node (node (lf 7046766629) (lf 124809065988122) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 990879885126008858) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986798647) (lf 1015813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926511228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1022408385884373028) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 127558247841818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1908953)) (node (node (lf 909820592747806859) (lf 12080627764) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740197) (lf 124809469526084) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696388745191374922) (lf 882808892869345328) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260711)) (node (node (lf 118209782161559) (lf 14362312790) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126003273486450858) (lf 882783596853805070) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 8781695141208057757862) (lf 3424613)) (node (node (lf 11476983971) (lf 124809469083662) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 6493974572352735019030) (lf 14564270279) (lf 14564270279)) (lf 1941713) (lf 98964973010996))) (node (node (node (lf 172037) (lf 14630469676) (lf 172037) (lf 172037)) (node (lf 105015240155307) (lf 1022425978204897318) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448465) (lf 882809991307231264) (lf 14027448465) (lf 14027448465)) (lf 14020088513050675347548)) (node (node (lf 927820697673220230) (lf 927841587252805686) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 124809469722716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725718605901) (lf 114361961513040) (lf 68725718605901) (lf 68725718605901)) (lf 3178809)) (node (node (lf 5972959257) (lf 8486529212276024311894) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 7674593210272011567118) (lf 13356277955) (lf 13356277955)) (lf 893003) (lf 3449251)) (node (node (lf 8412526037914533249156) (lf 1022435872601735188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 846773497035620374) (lf 13758980291) (lf 13758980291)) (lf 111830139851395718072385586) (lf 963872580610506759))) (node (node (node (lf 204807) (lf 8456732716) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 1044959919931719728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713788950) (lf 999920074293477408) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227913)) (node (node (lf 10805715087) (lf 119859250413626) (lf 10805715087) (lf 10805715087)) (node (lf 135802505322647) (lf 855771899526119436) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401054597152) (lf 122060287754328) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260741)) (node (node (lf 10805747853) (lf 126452293927014) (lf 10805747853) (lf 10805747853)) (node (lf 1026930679425286276) (lf 6789077440436839301140) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958059) (lf 3539327)) (node (node (lf 6715398561535624495238) (lf 124809469149206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 8560226081394077073430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056518695862450) (lf 113258019799047))) (node (node (node (lf 1253521) (lf 95665833902126) (lf 1253521) (lf 1253521)) (node (lf 12282405043) (lf 124809335242844) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 6789194543922755797030) (lf 135804116066455) (lf 135804116066455)) (lf 3326229)) (node (node (lf 14161191059) (lf 126457528238156) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 5534689832924518449166) (lf 12416639129) (lf 12416639129)) (node (lf 128108474179749) (lf 999920078051573848) (lf 128108474179749) (lf 128108474179749)) (lf 3178841)) (node (node (lf 2214780943) (lf 1022438071088152588) (lf 2214780943) (lf 2214780943)) (node (lf 8486466154191170060422) (lf 104466222317588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927727) (lf 927837189810274350)) (node (node (lf 11342766245) (lf 127558583386138) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 122056796831770) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023607) (lf 1032197)))) (node (node (node (node (lf 1138823) (lf 12080021548) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 124807321780260) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 8560027928508030550048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1108019664322756792)) (node (node (lf 9887797105876965343236) (lf 981883683135504436) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99517816152213) (lf 1022435875957178438) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388194831515674) (lf 990895283926433840) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440941)) (node (node (lf 7896026202252887867526) (lf 14630748250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911309487) (lf 122055320354830) (lf 105015911309487) (lf 105015911309487)) (lf 13282128667113555558440) (lf 3178857)) (node (node (lf 1351717) (lf 124804502077460) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 7231844335302459260950) (lf 15638012101) (lf 15638012101)) (lf 1908913) (lf 927841584031383557))) (node (node (node (lf 1220741) (lf 1015852) (lf 1220741) (lf 1220741)) (node (lf 105015240155279) (lf 138003608813606) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 990896382364319776) (lf 1728595) (lf 1728595)) (lf 210015244730478)) (node (node (lf 1187857) (lf 125356540198966) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 5903624713299868942348) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610245099727) (lf 122058945560644) (lf 122610245099727) (lf 122610245099727)) (lf 3391803)) (node (node (lf 12416393367) (lf 119855223930970) (lf 12416393367) (lf 12416393367)) (node (lf 14161600707) (lf 999895883829346318) (lf 14161600707) (lf 14161600707)) (lf 909355) (lf 3391869)) (node (node (lf 56628540153895) (lf 1044959918052671508) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698537163) (lf 104466222333974) (lf 14698537163) (lf 14698537163)) (lf 2007251) (lf 927853682484691020))) (node (node (node (lf 598033) (lf 837765196658720814) (lf 598033) (lf 598033)) (node (lf 3288703017) (lf 1022425979412856888) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881991) (lf 6789194542823244169252) (lf 122610110881991) (lf 122610110881991)) (lf 3178765)) (node (node (lf 11879456909) (lf 12483264570) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 846773496364531724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876195) (lf 999913479639531588) (lf 1876195) (lf 1876195)) (lf 3260743)) (node (node (lf 14832377997) (lf 124803965206540) (lf 14832377997) (lf 14832377997)) (node (lf 56630687899719) (lf 738671705165348884) (lf 56630687899719) (lf 56630687899719)) (lf 2056363) (lf 113258757996588)) (node (node (lf 8486322024707295297670) (lf 124805575901210) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 738678302235164698) (lf 121509793849541) (lf 121509793849541)) (lf 7852564533) (lf 14362402902))) (node (node (node (lf 1646745) (lf 1035923580129165358) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 138001998397510) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 999900283486535718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326231)) (node (node (lf 1220629) (lf 112158642536524) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 6493929531958414721038) (lf 1531963) (lf 1531963)) (lf 9003074083391570215076) (lf 3293529)) (node (node (lf 1318945) (lf 1022398488803180558) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 738672804676976662) (lf 4899528773) (lf 4899528773)) (lf 1958119) (lf 95666438127662)) (node (node (lf 11879653541) (lf 1022418281220735008) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945547) (lf 122057602236442) (lf 122609573945547) (lf 122609573945547)) (lf 2023657) (lf 119855223881735))))) (node (node (node (node (node (lf 286727) (lf 125353252061284) (lf 286727) (lf 286727)) (node (lf 15637881001) (lf 1022425977802244128) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 107764890763290) (lf 131405666967695) (lf 131405666967695)) (lf 16577667257)) (node (node (lf 1812045835) (lf 102266661453876) (lf 1812045835) (lf 1812045835)) (node (lf 6863008549520194945170) (lf 16846143678) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549291054346977304) (lf 999906880556400678) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3490079)) (node (node (lf 12147925139) (lf 13825458254) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559987) (lf 7674521152677973508110) (lf 105016045559987) (lf 105016045559987)) (lf 108203214782563297027211302) (lf 3539291)) (node (node (lf 6509830161) (lf 1022413881966198798) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 891795194289274902) (lf 5973286981) (lf 5973286981)) (lf 16040714415) (lf 12080685108))) (node (node (node (lf 1335435) (lf 12482723884) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 1022438072698765348) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750395921) (lf 7674638256163890004000) (lf 53331750395921) (lf 53331750395921)) (lf 2056411)) (node (node (lf 1171471) (lf 1035926878664048692) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 1022438075651555408) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126021967399051474) (lf 122058408656952) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3309873)) (node (node (lf 2214797335) (lf 1032288) (lf 2214797335) (lf 2214797335)) (node (lf 3825606689) (lf 855771899660337166) (lf 3825606689) (lf 3825606689)) (lf 1908967) (lf 3359083)) (node (node (lf 88255274414891845003001860) (lf 1022418280415428628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 999887088273063958) (lf 1663051) (lf 1663051)) (lf 958547) (lf 100064618610742))) (node (node (node (lf 188423) (lf 119855089664044) (lf 188423) (lf 188423)) (node (lf 105015105904783) (lf 124807321878576) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 999906880153747488) (lf 14430134419) (lf 14430134419)) (lf 3416479)) (node (node (lf 2214731789) (lf 1035927978175676470) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 5903633720499123699724) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967029966) (lf 127558248530024) (lf 14967029966) (lf 14967029966)) (lf 3375425)) (node (node (lf 12416458905) (lf 125352647884896) (lf 12416458905) (lf 12416458905)) (node (lf 11953832472922519257092) (lf 7674737325460087685134) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1941731) (lf 3539325)) (node (node (lf 88859811120685952419553286) (lf 1022413882503069718) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 122058542596118) (lf 42336231399437) (lf 42336231399437)) (lf 2023603) (lf 1035940073541779532))) (node (node (node (lf 1187975) (lf 117659421818926) (lf 1187975) (lf 1187975)) (node (lf 97318457376912) (lf 138003608961080) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804250415255) (lf 8560118002699601379364) (lf 135804250415255) (lf 135804250415255)) (lf 3162383)) (node (node (lf 1204243) (lf 102263037886522) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 990896381022142476) (lf 3825655861) (lf 3825655861)) (node (lf 57731139018789) (lf 999913479773749318) (lf 57731139018789) (lf 57731139018789)) (lf 3457359)) (node (node (lf 14832607373) (lf 1022418279878557708) (lf 14832607373) (lf 14832607373)) (node (lf 98531217821735768226848774) (lf 7969714097152671875092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8389501005) (lf 8321859589)) (node (node (lf 7046766631) (lf 15235268634) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 882793492458504218) (lf 130306155323533) (lf 130306155323533)) (lf 8523800663) (lf 15435874309)))) (node (node (node (node (lf 286739) (lf 126452763689062) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 124809469231136) (lf 3959791659) (lf 3959791659)) (node (lf 122609439662223) (lf 127556100358170) (lf 122609439662223) (lf 122609439662223)) (lf 16443580633)) (node (node (lf 13624254603) (lf 12080382004) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741530132) (lf 1022431477776384068) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384921) (lf 846777896827027504) (lf 14564384921) (lf 14564384921)) (lf 3326245)) (node (node (lf 3691175955) (lf 119861129461846) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 792711602964217870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131407143297191) (lf 3490145)) (node (node (lf 11208532131) (lf 936826794463068174) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 1044917583901573142) (lf 7047159881) (lf 7047159881)) (lf 1941737) (lf 1026919680147488820))) (node (node (node (lf 1597603) (lf 113256140750892) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 124807321796646) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 999900283083882528) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1711436586065756268)) (node (node (lf 113811198713999) (lf 112162400469046) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759956) (lf 124809469689944) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 8560280143281303289912) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 3825410069) (lf 15436071014) (lf 3825410069) (lf 3825410069)) (node (lf 175925618933792) (lf 8117288046444081840142) (lf 175925618933792) (lf 175925618933792)) (lf 1908937) (lf 3482023)) (node (node (lf 125906229469349) (lf 1022424877485293588) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996939) (lf 999889287296352278) (lf 5167996939) (lf 5167996939)) (lf 974899) (lf 927843786880041018))) (node (node (node (lf 1237127) (lf 125352782102572) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 1022435874480783408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 8117504229121800667168) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 5436088337) (lf 927843786141843514) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 104463000092684) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287299617) (lf 990906279982235728) (lf 53332287299617) (lf 53332287299617)) (lf 3178821)) (node (node (lf 50031738707987) (lf 1035953266943115364) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840344261) (lf 999920073085517838) (lf 125907840344261) (lf 125907840344261)) (lf 1958115) (lf 3441023)) (node (node (lf 127005338427555) (lf 1022425977131155478) (lf 127005338427555) (lf 127005338427555)) (node (lf 59929625468997) (lf 999907978994302998) (lf 59929625468997) (lf 59929625468997)) (lf 1859795) (lf 963883579015348302))) (node (node (node (lf 1253509) (lf 11677974574) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 124807858847814) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 999906880422182948) (lf 135804653068487) (lf 135804653068487)) (lf 3227925)) (node (node (lf 5570256915) (lf 119860458373196) (lf 5570256915) (lf 5570256915)) (node (lf 101717107974297) (lf 999913475881435148) (lf 101717107974297) (lf 101717107974297)) (node (lf 130307766132933) (lf 999917878491414608) (lf 130307766132933) (lf 130307766132933)) (lf 3408215)) (node (node (lf 120958896832652) (lf 1022425976460066828) (lf 120958896832652) (lf 120958896832652)) (node (lf 127008023109831) (lf 999890386673778708) (lf 127008023109831) (lf 127008023109831)) (lf 1941709) (lf 9060728876)) (node (node (lf 3825606697) (lf 124809334456346) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 122056528363546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575) (lf 1089660)))) (node (node (node (node (lf 1138821) (lf 95665833492524) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 1022413883442593828) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 6125057710773940551712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1908921)) (node (node (lf 1155085) (lf 8412679166894570913844) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 138003609059396) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388745191374874) (lf 891816092124102704) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3309863)) (node (node (lf 118209782145171) (lf 14362329174) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004372998078634) (lf 891790796242763790) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9076843046387410583718) (lf 3457381)) (node (node (lf 12013854883) (lf 138003608616974) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 6789122477532624715798) (lf 15638012103) (lf 15638012103)) (lf 1941681) (lf 98964502642695))) (node (node (node (lf 303109) (lf 786476) (lf 303109) (lf 303109)) (node (lf 97318524510351) (lf 1022431475763118118) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 891817190561988640) (lf 14027432137) (lf 14027432137)) (lf 1720444884832141422)) (node (node (lf 7600842263877932630150) (lf 117659958689846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 138003609256028) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 118760008024152) (lf 68725987057741) (lf 68725987057741)) (lf 3277113)) (node (node (lf 5973155865) (lf 1035945570361720918) (lf 5973155865) (lf 5973155865)) (node (lf 13624713411) (lf 999890386271125518) (lf 13624713411) (lf 13624713411)) (lf 892971) (lf 3187075)) (node (node (lf 1026919682161262724) (lf 1022438071625023508) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698520779) (lf 855780696290361366) (lf 14698520779) (lf 14698520779)) (lf 2023669) (lf 981886979388424199))) (node (node (node (lf 139269) (lf 810743598894448686) (lf 139269) (lf 139269)) (node (lf 8781505959233624260750) (lf 124807187726392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419007622332438) (lf 1044957170078908448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260681)) (node (node (lf 11879456911) (lf 12483035194) (lf 11879456911) (lf 11879456911)) (node (lf 135801968320663) (lf 7674566187574735667212) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944727638820388896) (lf 122060556189788) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342661)) (node (node (lf 12684894357) (lf 1022395190134030348) (lf 12684894357) (lf 12684894357)) (node (lf 1026932878448541828) (lf 855766402504769556) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1859787) (lf 100064618266668)) (node (node (lf 8486285992611741450374) (lf 138003608682518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 8560262110191096102934) (lf 114912724082885) (lf 114912724082885)) (lf 2007157) (lf 113258624172110))) (node (node (node (lf 1384593) (lf 95665968119854) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 16846143676) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 846773498109362214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162391)) (node (node (lf 12013723795) (lf 13691224140) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 675618011176157198) (lf 12416622761) (lf 12416622761)) (lf 134706081079461) (lf 3211609)) (node (node (lf 1812127759) (lf 124809469067276) (lf 1812127759) (lf 1812127759)) (node (lf 8486466157489772093574) (lf 122058542579732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735119) (lf 11678031918)) (node (node (lf 11879653543) (lf 1022407286104293408) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 122056931065882) (lf 1695823) (lf 1695823)) (lf 16577781975) (lf 1089662)))) (node (node (node (node (lf 1204359) (lf 98964368425004) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 1022424878559035428) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 999890387479085088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1024123)) (node (node (lf 81000834017446539126980612) (lf 981883683269722164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 124809469542470) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610379350227) (lf 122058408591408) (lf 122610379350227) (lf 122610379350227)) (lf 3457325)) (node (node (lf 963870386017198214) (lf 14630764634) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015844192430) (lf 1044913185855062030) (lf 105015844192430) (lf 105015844192430)) (lf 1621353597059530792) (lf 3228009)) (node (node (lf 55528894308389) (lf 1022405086275698708) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335817) (lf 7305631311597431685142) (lf 14564335817) (lf 14564335817)) (lf 15638077617) (lf 927841584031383559))) (node (node (node (lf 1351813) (lf 1032236) (lf 1351813) (lf 1351813)) (node (lf 131404458762415) (lf 1044959919260631078) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 122058542678048) (lf 6107619411) (lf 6107619411)) (lf 1720444884832141422)) (node (node (lf 1140973581) (lf 12214829110) (lf 1140973581) (lf 1140973581)) (node (lf 11437512780695877238806) (lf 6051198665889813790732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610177982670) (lf 122059079778374) (lf 122610177982670) (lf 122610177982670)) (lf 3473723)) (node (node (lf 14563877015) (lf 8486529214475047567450) (lf 14563877015) (lf 14563877015)) (node (lf 14161633475) (lf 104466222268430) (lf 14161633475) (lf 14161633475)) (lf 811051) (lf 3416479)) (node (node (lf 56628540203047) (lf 124804636295190) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 122058408378390) (lf 13893197963) (lf 13893197963)) (lf 2007219) (lf 13691297868))) (node (node (node (lf 335897) (lf 112161863598126) (lf 335897) (lf 335897)) (node (lf 3288702993) (lf 1022431476971077688) (lf 3288702993) (lf 3288702993)) (node (lf 135804653084887) (lf 846773497975144484) (lf 135804653084887) (lf 135804653084887)) (lf 3195149)) (node (node (lf 14026940557) (lf 12483280954) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 7674638245168773726220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892579) (lf 8560226106682844512324) (lf 1892579) (lf 1892579)) (lf 3293511)) (node (node (lf 14832607393) (lf 1022405085738827788) (lf 14832607393) (lf 14832607393)) (node (lf 56630687948871) (lf 122055723008020) (lf 56630687948871) (lf 56630687948871)) (lf 1663147) (lf 1089580)) (node (node (lf 1384489) (lf 124805710135322) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 747685501624123418) (lf 121510062301381) (lf 121510062301381)) (lf 2007269) (lf 14630838362))) (node (node (node (lf 1646761) (lf 95665968349230) (lf 1646761) (lf 1646761)) (node (lf 12282388643) (lf 124808529952848) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 8560118003799113007142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162395)) (node (node (lf 10182836929063844724740) (lf 119860592590926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1414197357163462698) (lf 846759202847375374) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 1892455) (lf 3342681)) (node (node (lf 270361) (lf 1022399588314824718) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 792716001010728982) (lf 5436416071) (lf 5436416071)) (lf 1958095) (lf 95666572345390)) (node (node (lf 12416524453) (lf 124807187529760) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 122058139172890) (lf 114912858300559) (lf 114912858300559)) (lf 2023641) (lf 125351037239303))))) (node (node (node (node (node (lf 548871) (lf 125353252077668) (lf 548871) (lf 548871)) (node (lf 8560118009301034123428) (lf 1022431475360464928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439695047) (lf 114361960628250) (lf 122609439695047) (lf 122609439695047)) (lf 2007273)) (node (node (lf 1812062219) (lf 112162266251316) (lf 1812062219) (lf 1812062219)) (node (lf 1482805) (lf 127558584090728) (lf 1482805) (lf 1482805)) (node (lf 1549287205854838808) (lf 999907980068044838) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3227941)) (node (node (lf 12147957909) (lf 981897976920883278) (lf 12147957909) (lf 12147957909)) (node (lf 105016045559979) (lf 7969669057857863204878) (lf 105016045559979) (lf 105016045559979)) (lf 135805324288199) (lf 3318163)) (node (node (lf 10805772432) (lf 124807187382286) (lf 10805772432) (lf 10805772432)) (node (lf 7047028805) (lf 936831191234068502) (lf 7047028805) (lf 7047028805)) (lf 1958121) (lf 12080701492))) (node (node (node (lf 1597579) (lf 102262903357484) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 1044959919126413348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 101553310987325458780586000) (lf 999895885037305888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056379)) (node (node (lf 5301985295) (lf 1035926878798266420) (lf 5301985295) (lf 5301985295)) (node (lf 134702322458773) (lf 138003609157712) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126021967399051466) (lf 122058542874680) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3326257)) (node (node (lf 3825410071) (lf 15301836900) (lf 3825410071) (lf 3825410071)) (node (lf 21475295280) (lf 7231844330904412749838) (lf 21475295280) (lf 21475295280)) (lf 15638257865) (lf 3391851)) (node (node (lf 88255274414894044227608580) (lf 124807187431444) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5302231115) (lf 8560009908611962896406) (lf 5302231115) (lf 5302231115)) (lf 958515) (lf 1035927978913873974))) (node (node (node (lf 319495) (lf 119855223881772) (lf 319495) (lf 319495)) (node (lf 105015105872015) (lf 1022424879364341808) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 8117459193125526880288) (lf 14698569923) (lf 14698569923)) (lf 3482023)) (node (node (lf 3288473613) (lf 100064014860342) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 855766401967898636) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555800657) (lf 990899682912469060) (lf 53332555800657) (lf 53332555800657)) (lf 3408193)) (node (node (lf 14563942553) (lf 125352782102624) (lf 14563942553) (lf 14563942553)) (node (lf 97926681079912863791333380) (lf 8117504219226196017166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056429) (lf 3359103)) (node (node (lf 88859811120685952352403462) (lf 1022418280549646358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 1044939577221775382) (lf 51132727140421) (lf 51132727140421)) (lf 2056419) (lf 112159112544332))) (node (node (node (lf 1253511) (lf 119858445107246) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 1044959920468590648) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 104466222448676) (lf 122609976631495) (lf 122609976631495)) (lf 3211535)) (node (node (lf 1543675923) (lf 1026922977944174650) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 122058542514188) (lf 3825655833) (lf 3825655833)) (node (lf 107598678076773038304280644) (lf 8560226107782356140102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178833)) (node (node (lf 103364831641740) (lf 124807187365900) (lf 103364831641740) (lf 103364831641740)) (node (lf 118211393167559) (lf 8117288049742616723476) (lf 118211393167559) (lf 118211393167559)) (lf 8389500973) (lf 8926494764)) (node (node (lf 3288670245) (lf 124807723647002) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 891800691847462938) (lf 121509793800333) (lf 121509793800333)) (lf 8523800631) (lf 15436128358)))) (node (node (node (node (lf 548883) (lf 126452897906790) (lf 548883) (lf 548883)) (node (lf 3959808043) (lf 138003608764448) (lf 3959808043) (lf 3959808043)) (node (lf 131405532684431) (lf 122059749982234) (lf 131405532684431) (lf 131405532684431)) (lf 16443580601)) (node (node (lf 11476787339) (lf 125356405981236) (lf 11476787339) (lf 11476787339)) (node (lf 11363716796102272647188) (lf 1022435875822960708) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311374549144) (lf 8560118009296671146032) (lf 119311374549144) (lf 119311374549144)) (lf 3162407)) (node (node (lf 5838921751) (lf 14362083414) (lf 5838921751) (lf 5838921751)) (node (lf 1126004373065261234) (lf 103363622682638) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9076870068535266394310) (lf 3514795)) (node (node (lf 11476967587) (lf 1022431474152505358) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 6051252714582900473878) (lf 13490512069) (lf 13490512069)) (lf 15906709713) (lf 1035926879402246196))) (node (node (node (lf 7158066364012550996100) (lf 113258019799084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842871013457958) (lf 138001461329958) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14027448525) (lf 104466222415904) (lf 14027448525) (lf 14027448525)) (lf 1711436586065756252)) (node (node (lf 113811198697611) (lf 8043708257722201391158) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002839869819446395028) (lf 138003609223256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555817037) (lf 107764891746372) (lf 53332555817037) (lf 53332555817037)) (lf 3408183)) (node (node (lf 5972893717) (lf 1032316) (lf 5972893717) (lf 5972893717)) (node (lf 175925618933792) (lf 999887087736193038) (lf 175925618933792) (lf 175925618933792)) (lf 1908905) (lf 3424627)) (node (node (lf 810740302977712260) (lf 1022425976996937748) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107553867) (lf 7305658333195195957270) (lf 6107553867) (lf 6107553867)) (lf 811059) (lf 12483338298))) (node (node (node (lf 1368199) (lf 126452159529004) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 1022438073504071728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 999913477223612448) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 5436219409) (lf 927843786276061242) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 122055186137100) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401323098144) (lf 122059750883408) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195205)) (node (node (lf 50031738707979) (lf 1035953267077333092) (lf 50031738707979) (lf 50031738707979)) (node (lf 918844288368394372) (lf 5903633724897170210836) (lf 918844288368394372) (lf 918844288368394372)) (lf 2056431) (lf 3473791)) (node (node (lf 127005875298467) (lf 1022431474689376278) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 8117504223624242528278) (lf 51132458639373) (lf 51132458639373)) (lf 1859763) (lf 1035941170838618119))) (node (node (node (lf 1384581) (lf 963865986091106350) (lf 1384581) (lf 1384581)) (node (lf 3959840803) (lf 124808529936464) (lf 3959840803) (lf 3959840803)) (node (lf 122609976533143) (lf 8560280132286187012132) (lf 122609976533143) (lf 122609976533143)) (lf 3277077)) (node (node (lf 10134659219) (lf 13690994764) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 999920072951300108) (lf 12416639157) (lf 12416639157)) (node (lf 134705812644037) (lf 8560262142076933308496) (lf 134705812644037) (lf 134705812644037)) (lf 3424599)) (node (node (lf 2214813719) (lf 1022431474018287628) (lf 2214813719) (lf 2214813719)) (node (lf 7896134315035445444742) (lf 846773496901402644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906676941) (lf 819750798753185838)) (node (node (lf 7046832169) (lf 15235530778) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 1044923081459761178) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023655) (lf 1015815)))) (node (node (node (node (lf 1204357) (lf 95665967710252) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 1022418281489170468) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 6493992592248802672672) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1777849)) (node (node (lf 42334217707533) (lf 8412697181293080428596) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996995749) (lf 1044959921273897028) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696388745191309338) (lf 936852088397889584) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326247)) (node (node (lf 819738705199775878) (lf 14630518874) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685107381) (lf 936826793187557390) (lf 12685107381) (lf 12685107381)) (lf 9076870067985174806694) (lf 3424615)) (node (node (lf 12013887651) (lf 1044959917650018318) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 846764700942467094) (lf 14027399365) (lf 14027399365)) (lf 15906513073) (lf 837769595309211702))) (node (node (node (lf 565253) (lf 15301640236) (lf 565253) (lf 565253)) (node (lf 105015240155303) (lf 1022435873809694758) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 936853186835775520) (lf 14027432081) (lf 14027432081)) (lf 1720444884832141422)) (node (node (lf 927837190414786694) (lf 119858981978166) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772698647) (lf 1044959922884509788) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 14899724476) (lf 14832853197) (lf 14832853197)) (lf 3309881)) (node (node (lf 10268893333) (lf 117656200904790) (lf 10268893333) (lf 10268893333)) (node (lf 14161584323) (lf 846773496498749454) (lf 14161584323) (lf 14161584323)) (lf 909411) (lf 3219847)) (node (node (lf 1026919682362613892) (lf 124809469132820) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758980235) (lf 999895884366217238) (lf 13758980235) (lf 13758980235)) (lf 2056437) (lf 102263642095674))) (node (node (node (lf 204817) (lf 7600878309163263246382) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 124807321944120) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 999890387747520548) (lf 122610110882003) (lf 122610110882003)) (lf 3293449)) (node (node (lf 14026940559) (lf 125356808634426) (lf 14026940559) (lf 14026940559)) (node (lf 7010591510958326464662) (lf 999887087601975308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827491) (lf 127558248546408) (lf 827491) (lf 827491)) (lf 3162439)) (node (node (lf 14832378005) (lf 1022398488668962828) (lf 14832378005) (lf 14832378005)) (node (lf 1026932878649892996) (lf 7969669061156398088212) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1859755) (lf 102263641554988)) (node (node (lf 8486322021408760414342) (lf 1044959918186889238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301387) (lf 999920073622388758) (lf 121510062301387) (lf 121510062301387)) (lf 8389566565) (lf 113258154016775))) (node (node (node (lf 1646737) (lf 1026916380874407982) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 127558584074344) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 999895885439959078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543)) (node (node (lf 14161207443) (lf 13691240524) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 5903633721598635327502) (lf 12416622745) (lf 12416622745)) (lf 9003074085041039229124) (lf 3227993)) (node (node (lf 157232310468622) (lf 138003608600588) (lf 157232310468622) (lf 157232310468622)) (node (lf 8486466157489704943750) (lf 999913476418306068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735087) (lf 11678048302)) (node (node (lf 12416524455) (lf 1022408385615937568) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 103365904564250) (lf 44535523106831) (lf 44535523106831)) (lf 16577781943) (lf 1032199)))) (node (node (node (node (lf 1335431) (lf 98964502642732) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1022425978070679588) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8560036935707285307424) (lf 1712209) (lf 1712209)) (lf 1040507)) (node (node (lf 13758472331) (lf 98964503003188) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 138003609075782) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610379350219) (lf 1044938479454978096) (lf 122610379350219) (lf 122610379350219)) (lf 3522861)) (node (node (lf 963870385950048390) (lf 15301640288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819316918) (lf 6125039686479826386958) (lf 12819316918) (lf 12819316918)) (lf 1621353596925313064) (lf 3260777)) (node (node (lf 55528894341157) (lf 1022407285298987028) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 7674566193072293806102) (lf 15638077641) (lf 15638077641)) (lf 1712305) (lf 927841587856785462))) (node (node (node (lf 1613957) (lf 117654187327532) (lf 1613957) (lf 1613957)) (node (lf 131403519221903) (lf 1022418282294476848) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 1044939577892864032) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 2214731791) (lf 12214845494) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091763) (lf 7231790286609372577804) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610177982670) (lf 122059750867024) (lf 122610177982670) (lf 122610177982670)) (lf 3506491)) (node (node (lf 10805780629) (lf 1026940570130219098) (lf 10805780629) (lf 10805780629)) (node (lf 8338874188302428700867) (lf 122058408312846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 614443) (lf 3441021)) (node (node (lf 88858040197222780681601030) (lf 1022405086409916438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 882809990636142614) (lf 14698504387) (lf 14698504387)) (lf 2056439) (lf 13691314252))) (node (node (node (lf 598057) (lf 113261375242286) (lf 598057) (lf 598057)) (node (lf 11215841098488869093392) (lf 1022435875017654328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 8560081973902582349860) (lf 122610110881943) (lf 122610110881943)) (lf 3244301)) (node (node (lf 11879587985) (lf 981886981670387770) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 999895883695128588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859779) (lf 8560262135479863541828) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 12684796045) (lf 1022407284762116108) (lf 12684796045) (lf 12684796045)) (node (lf 98530627489893313900199942) (lf 6789122476433113088020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224444023323630321834) (lf 9060483116)) (node (node (lf 2751782949) (lf 124806381305882) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 792721498568917018) (lf 130306155323589) (lf 130306155323589)) (lf 2007221) (lf 1106016))) (node (node (node (lf 7379454317793767374980) (lf 7600878312461798129716) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 138002669486160) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 104466222465062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 1243006692703223812) (lf 13825212494) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1414197357163462682) (lf 855766402102116366) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 57731273252903) (lf 3359067)) (node (node (lf 270353) (lf 124804099424270) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 103364159553558) (lf 5973286983) (lf 5973286983)) (lf 1958063) (lf 819754097288069172)) (node (node (lf 15637749925) (lf 124807321747488) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945543) (lf 12752224282) (lf 122609573945543) (lf 122609573945543)) (lf 2023609) (lf 126452897726560))))))
set_option maxRecDepth 524288 in
private def p22322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x333c1fb8cc8964f2c9c5cd817517c92cb65f58ba302ea2cb270ec20d1ae21c5636086cb0e29386e26c85730bd6386a6d6c5d7041e386239dcdad0e75386e0de85029c3315dc31bc61d0c6d385e2eb85610c5b18743164e1589ba35ba34ec72d0d39384e01d803d1c23269c50c828914a934b618b803b007a177c6964d059a0a0ca2317c61d0c5d35be29285ef1bf918de3168d6f0c6d383e7078cb88dcb1cb43724e0f89ca32ba706c1810651382e3a2864b064d363e30e8d8f0c591aae0cf86aa8d37067c34d4e098f2238162ef8e049c0f188c10782fc8e2b1d4c6c646ab8ac6135c2ed826905ca13a414587150e5a1aaa34dc5db09ae158c12c820b09d2088c38987330d3537e612c8df8857309a417282b89c0b00ec01e82731c091a863a486a09c0b0bbc1574e0383be28f26f1cde300c1380611a823b062937fe035806f04c937f62bd85109bf734d43624df9841608ba27bc4db0bba14a427b4df78e5a1c526fac62704760c82329c7310ca60182215c42b1b9f373c0304df38e261ccc39f4df1846e07526f7c6f30ceb1cd433a4dd5828a3752315c4b10c55195632a80609bdb379c07f8deb8dea19ae39b866a9bd312cc47d4de7870a12226f2c0610132378e32e86509bc312c425988ee9bbf246c49184af11e9377615d874d0d631ccc358472f8bb616ce399872f0b65199639a86648c7b0c7c12645018bc615c423d83590c7a1c5c2804ddb841a35c26ecc6250981197639b865c9baf0c8416c4dd581be01fa6e9c0e100fd195632a80ff0e5619ba6e8c4891ac701846b186f89b9f373c32946f7871204cc2668489085a1bdc6e7c7310dd11a1e39886869b9b201c405807e9b97035c03f4dc99a0a0c9a6e3c14900fd37162bf82509b87049c09a84529b7b0c046de849a9b83110419d836e9b7f0a0c1408d7e9b7b1b043658704857b17b415e463b8c4218ea6ddc0df030d1bbe39986ee9b731b2c36047198e5a1c623a3c25904611ae61b6850e8c6f1d1c35c861f0c6e16b417e4db78e7236d63a487470c6936ce69a87389ae3188c6b844998c46052c68382ff0a7e12626d8c43d092536be2e7855e9b5b1cf43854dab81aa02ca6d4c5550b9a12a215ec10f0579125e32484969b4f10bc20b4da584b20caa6d1c6270e520c4c67e82810506360a33ec7350cf933ee6b180608e53189c2ae8219043633ea35bc7070d6d150639485409b270eec6c94da18afe09326cfc61d0bca18e26c0c6270ba20a041418d810955367631384a50ba20c52322c6450e7535de31083ab0aca35da6cdc2150abd36666bf855e9afb1b1419546ff8e921bfa24bc621092e125429c8d7c9b2f187c31d4d3b8aea18ea386c61d0ace0964318832b0c9b1cec39e86c68c9318743a3874b0c9a191439c87011a7511f6324870c88ef11f42e184769b2b15dc69c4d938afa157a6c8c3bd077200ba6c7c7271b1b187c2f185710c6d141626c85049b1713742c0836d0bea145a6c4c1f903e613e26c3c4dd09c20752392c5410e721d2439247038c921c0a315c61f1a6618ac691c7390c9a1bfc3a38d229a670ebc2ba861f0b46169431a8d330925361639e87009b070f046c0c3bf005d35fe1db83b3005d34ce69987008e2f1c5c3a64d7d8b5618d26bdc4df09c200ba6bcc5e50c691b8639686e09aef1d2c32287010e8e193439c84b30c5616942494d758ade157a6b9c0a5082d1c9e6b787468c8f187c32347178e661c5a351c7270a81191e105863d0e9e191c3518259045d35c613682fc97f304f408b46358c3e18d25dacbb502de2fe26b7c7490e7135b639686a29ad71a8c396874e9ad302e405b802300e604626b3c1d30b06075a6b2c0ef0211358e39586549ac309fc2e980f705b5357e19983709abb00f40f9818d03650ace16382f885530aa42de82b29ab703cc07885d29ab3045c2fc81189aaf09cc16d4cf78bee33da6aac5c50ba211d222ec45708ba174a6a9c03b028201fa6a8c4dd0a1a157a6a7c18d036135362ef82ac8673014419c83b106dd33d60c9821c880f101c60f837506e60ffc19983e8983f0e3c1c883e8880f101c67a4c1b8762157a60acc15183e077c60d4c1583ca07ac60a4c1783de07ac60b4d4b809e07dc03f4d49876a157a236c46d08ce174a6a3c051072a01fa6a2c52303650ac617c85df0561350e0a98159056134fe0f98d3e9a8305140c34d3f809e06340eb46d78e6a1b5a69ec61d0d721afc32686490e721c0c69dc495092e16942998632893316c424c4d398c3e179c31e4d3780e6123a69ac7490d7134ce322874a87a710841d383d299f333e42554d3188421342688c4d70bb6158c6884d2f85ca0ca2696c275056134ae26d84f69a5317e42e94d2784ae0892692c625076a12a2691c61f0aea0ebc31a85ab0925348612c86c98ea60cac325c64b0d91347e68187089a3b0d2c0174d1b8c4a110425d83bb09453466312844109760eec2554d178bb2159c3164d158c3e18e431d85a30a6218b2687c2ff0b4e343a689c74b0d771cf435d4d11833e13aa687c3010a6a18b2686c61f0dfe1c0432686450e721d2c31585310c69342e2a0874b0e4f1cf43934d0986660e3c2ee83529a0f18840a583009a0b1b14681c7490e8d34062b3863099ff179c31c4cfd895217441894cfb895233e62238449005d33de26e858303a2145a67ac33906ed) (q (ReplayFast.packedGroup 6 0x382c3188e170ace2102196c937126236343a9864b03020cb26d7c32304660c7c1d886270abe137c26d835307620fa41f681651b5d3ab601f803907d93aae16282371cc93aa63a586450c5d36be31382150b0a36bc1894e5186260c3c2f98e509a53189c13d8d288e931d241284ea782720472752c0d3016d3a8e2c081cf0a2d2c960ba8b249d4307ac67d4def8cc219ba2f6cdef090d0aee08785ed05753a5e13d831b1d2d3a7e2f286389d3b052c17f4e9b8aca18c274cc5ab0a72124a15dc2e504d20aea053c20b014d3a5e10a83149d2b0bbc7434e939b2e18e429885a30c651c860a587209d2309ec2e94e8f8b0217d41b6850e9d1b067c2ed84e89d17052c6cb86390a7616b41814e898aee365a743c2731a993a16303850e9d0709cc17782aa9d030c5c73fc2751ca639c618b8e709cfb36442af4e7b8c6639e639386389cef38d41894e4d8b02393273ac5e11a5534062ec8d009ce702240174e1b8aea34e238bc137022d17ae38b8e1a8b6713642f585b29ce309d41874e6f8c9218e239ac5790e6939b610d83108463176431740a7814e15e41184bc382de2f0a735c0a70af20fe217fcd3d05fd39a609e811c9ccf03641f64e6583ee0762731c2750559398609c81169cbf16142af4e5d8c72347c2674e5b876a12dc2544e5984ea174a72bc62f1cab1cec2674e538626394610a83229b9f373c2144e4f8ac2175c3194d898bde3622726c36d0825392e2e98e43866e0d3a6dbc5670c59343668684930a6614e46db86329b13148c28785150a86160c6c48e4303a53926393862c9c8f18cc39c8d031b2d39160c881ae9c87063427c4e4186660dba71fc62d1b660bfa71ec7430c6538ee0a082f89c03177c17c4df1868a1b0c0304dd58e56105a1a6c56f069a34aa6dec13b022d36c618b83129ad3080417c425384a2094c10981d69a8b08541864d0f84d60bfa680c5670c65188625783ab0c4133f62578cfc99cb10846724cff81ae02da67ec3ab092533e60c084ce8e93034c03f473d88ee11d422281168e6f035405b47358416150220ac55108291cce19983728a03187c28047318c4636f2396c1fd1a891cae0258e3a8e47189467c47218c3a343a37bc0cd0ded191e2bb8646880f0144203471f8c4e33f2281c4d90a051c763138e008e27013c6f8470f84023752310c6211b611c1e30e8d00856704ec1594701809a35a237ec61f19fd139e26b84e6834700d40d141a5806a06920d0c03503410d1e01b8346868b00dc1a24349806e0d2204ec031013902660188098813700c404d4111808a0442080c033020102a602180a88383011c0e041c3808e070a0dfc047037d071e02381c6820700cc08141a7806a069a0e2c047038903fe01980fe86c301241b0436380920d8a1afc04906bd0d9602483648c73187c31c46ad8e921ab2340c7490d01004e39580128da71cac36946938e561a4a344c72b0d11198639586608dd71cac38f46db8e561b6a368c7310e391b2e39886d08cdb1cc4336469f8d961a7a342c70f0d09150639685408d531ccc35446d58e661c4a361c6c30da91b7e36187228d9f1b0c37e46c18d861baa352c6c30dbd1a5638387208d1f1c1c352468b8e0e1a5232cc7070d15195e39b86ce8c7f1cd431f46518e6a1a3a030c65900c1193e32b80608c87194403046418c9e0182009c641002514fe321801289371b0436587530c690c060a582ff0b62187c180853f0b5a14ec31a874b0e7a1c0424d4d3b8c3e34ea17ec62305f90bfe31182fe8607188c18146338c3a18ca318c61d0c61126e310849a8927188424944958c421252274c4d709d113ae26b84ea9c57012c7154bf9809a2fe26d5c04b1b5537f626e8dfc9c3f10bc70f4dc180a237026acc04d1ab1359e0278d669b13136c6c44d65807635926afc0511abd35e62ba8d789a9f07cc6a741d3809e074a0eac04f03a9075e02781d683b7013c0ed437380a20dca1bbc05106ed0dc6028837086df01441b7437580a20dd20ecc04f03b106c601e81b0894f189425344a58c4a129218ac627062912ae31284aa8947189425144a98c4a12a20ccc4e103310cfe26f833e816b012c05a40b9809602e228bc4dd0a2d046602681188237013408d411f809a047a08ec04d023902de02580b68163012c05840b3809602ca051c0390145042601d8108822f013408b44f989b613e228ac4dd0a29144e26e85128a231374288450f89ba143a0d7c03d035d06de01e81b6836700f40d941b5807a06d21a8c03f06a10d3e01f834e86ab00fc1aa4353807e0d4a1abc03f06ad0c36313830c861f189c18743118c4e0c42189c6270625345e30e8d1689f7136c27d4e2d809638b2711c61d1c4513de2b584f69b5318946d44d87809e361a684c03f1a1118fe31f80129c7702c40478e398122157a07ec06101fa19ac328433b86e6137c19d85d29c6f174c07c8e309c6b155c10d82190ba638ce2218445005d38c62ab8e309bdb04bc01b8dec9c6315540498d7a9c5f31d464682b71765140e2b885029c5b035c1fe8e2b812202ca714c21506360942713c04b009e093a6b7c4dd03a235ba712c563033e088a711c6210c3e250a35cc5f10afa137429286b89c43014423b43f9874e10841fc49358bc6179449a42f185e60bc25f5c11317d5387e2be83b108312fae246847685e30bc403f4ba39682) (ReplayFast.packedGroup 6 0x60c3294f7781f235ea7b9cf73152e0e0c5544e039eee380c5134f89826604ac4d94f878596075a7c2c66f01fd3e0e0688c1e9f0303147bfc08501313aee26d84e11d753df606780c1131d3dee15b88809ef329bc2668a709eef07ac0f28a129eeb00dc01a8a1c9ee70e2c1c38a8c9edf3dbc3214f71818a03344b74f6f8cd6040a7b6c3e706a93dae1508f629307011c0218982947b3dac52981e114793dae0f781e514513d3e1c98f4e9ed326cc26689b0933326bc22789989ecf03a46f64f6586fa190a7b1c4db09c23cf27b0ca5d14b20f244b24f5f89ca280a7aec6d30cf12736024804513993d6e2e085cd09ba137c23d847907fe0dc27a4cf5914163d245044f599eb213342658aaa9eb32a942648aa29eaf136c27081ff03653d562018ec29ea7136c26f83529e9b3d344fb4f518d2a193a7a7c4dd09be116c1b94f4d89fe28127a5c3dd072e0d427a4c4c7140d3d1e51389bb0512299a7a2ca67064a294a7a1ca1709ca29627a0ca0b14c20c945274f3f83ae093279ec1fd03653cee2ed84e505153ce66ed8dfb065517b617c82b50bda04426b1cd6309053cde2a1854b04a13cd6199835288e711ac23985d29e6707dc0eb4d65826e3592798c18d035d0c36140821906193cbe27d81ff1a553a162f78e850ba52b8e5718c69043e3272796c5ff0c16174a733c0e11ccd3cae25b8da29b0317446c04f298aba086410d87229e4f0ed42514f2583fa06da791c5f305b53c862f2843d1e3d392672486349e3f12c46864f1d9b52157a78dc13902313c662e8849d0e520c5278bc13b0239360625583c11b013c5622084749e2719143164e918be63a42788c34109cd3a463138e909e1f340c6c64f0d8e061d0c3184f0b84e6174a784c20d05f93c1e0a38f0581c2061a781c279020a0ab2780c5c30c35355e2f982ef1aad3bfe0a1848e9dfb110472d4efb906a20cc258883a8c1b03d407b86018c1a18042e94ef98512068208dc11b1def03dc07a85d2839b084c0e6858304993bd6014802501a604e405881cb022d141e28386409de7039c08043f38a8615441f643eb87e615241f54ef1850208641894ee186f60cc407f8ee106893bbe000809a9ddb13fc0e083650d2f1a9434b4c1b86a60d3c2b78c1a8a0f19440df822b016113b61cd83fd0abe13b41ef835088c3141c2308372833b06741a4467b8bc213ea20dc6a50cf5105620a841a9dd701240228bcc9dd3193c347825e8d870d1436186629dcf01f403c848e9dcb051c0c34ee380f6061a770c6c30ce53b7e36283289dbb0e043294edb8bb218b275ac2731d690f962fb858303a2144216fc3d907ca157a16bc2df0b8a0b5a76cc12f01ce113c0884dfd81a237f276bc19103650a9e0ff80291ab60a9c76ac4f103653b4e2ee84f89da30b3416185d29d9f13cc1a94ecd81d203fa765c52306a13b261ff846f06dd19c633580fe8cb319643384ec786661ccc29183529d8b020c05444ef89de0d4a761c08901a202ca760c5cf0b820b722d7c5a90b5e3afe31a8ebd9a260bf275dc1fb03653ae60fe81b09d6f09a4172828a9d6b17cc16c4e6f896239ba758c0df1a8110ae1c484cd019a10aa6fec089014501562be842f0ada01546fa4919815a0c822d6c921096224621b3c44108f10d366f984e6832716b417e40558afa10bc1d88193083215b402a834c832701542b6842f0afa18542d0834d085e15f42b686150b4201541d88ead082e014430585ff032637f43138eb106420d9c13182f1063d37f602882010762157c1198eb506460afc236833a8327080470a8dfd046e074c18e81930c4e157a6fec2c9058a37f275ac07704c93aae06080bf18492dae06680c316411b460198037006a2daa0e2c1e103890cb616282470645015630a832d085e15b42be85a109b6137c1d88eb500aa3ada233c389155101561fa84dd1d563ad42338ebb0402136c27083c301b606c475c80471a8201544cb8a111552289c0618133071200d475f4055808e0e340f2851d0da21a543748055140e28844c78133006a02fc32740558852015c02a8ebc9d73284c51a8a3d130607ac1c48eb89d7f077c6e74ebd9b9e030c06689809d770f0c5518a37156207941c589911d73030c21486e90da2147275bc3ed071e0d4a233c5c10b8e13741d8840d01aa119a75ac201076236bc20b432d885e15b41d8857d065a105c30a85a1040236ba759ca9b146e13fc5584df58c2a16821a6c0d5047637d4395432d885e15b42be832d0c2a0d342d04eb18c4a37d42608418869b0ec427e844d0e660fa41a684b709813abe163811c9a53193c34a851e869b08041d8834c88cf08ec233873307da307e04480b08e670e3c3994467840201441d88ead06ce01fc09d84790b7617442e68466912f06240d04841899a37b2233c46d069b36bc20c432d80a213f4217856d07623ab42be82e30c2a182c2d08257183e0d3423382f106ce0cb2233c3b10ada10bc2be807701aa036c131841907da1ccc1998466869b307c179842f0afa15b42d0820100a20ec4756834d06d60d9c03f80d501b6098c20c83ed08cf119c1908d2909b60d4a203c5d9112d0d3627e842f0afa15b42d0820105c60d3412b84fd076236bc20c8407095a21021a6cd2b069a1cca6d7c23b01aa099260fc42f0afa15b42d0825707620b8c6d7834d06ce307c256832d1083))) (q (ReplayFast.packedGroup 6 0xb3402e802b0caa0de430183c305420e147f542a196de2b6c30183c3059a039402e865506f200ac64c8feb06f20dec1c18c95192e0a941508c2086870f0c1bc84e306860d44649460381ca03fc3378661013602145fb42cd808a0b345d9429387420a4a2dac3f507ee3fda284c3c715b611b60ad8c9a883704bc0968c990c323232166c0290056012402382cd192a31d408a83950a160dca168c0490ca90b360248047192a400c63a42b1966e3ecc64e42a797662904521860c854b051c07082a285430e540158c9d08b63ebc7f741bb8c26326202fc11108360d8a02ec05d191a07c464f81e918ba078c63a81dd00522904521805f054e14240eb82d11921017e02e8c8d03e2327c0f48c5d03c631d40ee8029005629045218b6f1d9e324c0dd81b31daa138c15081d703aa09fc02f860100ba32340f18c7505622ecc5208a430b8635845fb82471ffd017e0ee805d191a078c63a802903ae09fc15a81f1193e0ac45d9805f0046007400b802b1482290c64c82a5192a17b471985f908da11e2152c3311db23d741a442a180ba32340f48c5d03e2327c01481dd0376148c0d94293828e3eea0ddc05d04f235320cec4870ce21bd202ec2b117660a4c64a819d050e06ec1508b6f00ba186464c42a18376067413c82cd03ba00a45208a4301e60a9415085d318ea14240eb405d889e017c02e8ef30ce61b3c24341bb993e00a416682930e5a07740f28c750bde075a0cec293059a077401485b5033a327c0f581e518ba31d40d98d8903ad06762da8293192a0b341588bb300be0774014802b1482290c30c8c99089e0674271860f03ae31d40ef8c5d1d9e324c198860316de0d2436686d70cea0d8c0dd8ed88c07180c6ad460f859a36220cec2b117660774014802b1482290c0d98c5d03be31d40eb84fd0a12356c5b78ff50662017c22783630db219ac32b819c8b6b0a4c16680290b6a183c396c1dd193e079463a81d71ace143a149c1dd00521cb464f81eb18ba0a4c2ee85df03650a4e0ee82cd00521cb464f81e518ea075c2f781eb18ba29045218d5b035e2dbc0ee82cd00521cb464f81e518ea075c2f781d303d631748008a4114860a1c149844517ee401430b8c98a00b0ac45d9805f00ba401403b8391192e3bcc33986cf09121334803c187184140161588bb303ba00ac151836f015a3ffe0ba8b368e5b0b341588bb300be01740ee8017005229045218603072a183c30c90031ab6326463a8b6f03be3174802872d050e3bcc33986cf1ffe121a802c2b11766008c00e8017005200ac1b883731c6611e42068ffaa003185480050038a16075a800c2f703ba00a464f81eb035e31727ffc2b1176600ac2268c9d1f5e3fee59b817517ed13c61f488ec859b0b3462e81df09e1067602f805d033a3bca7facc931fe70e6c1a942cd8be60b322f6c39506e50b3616685ec9f67103405945ed993e0794278cc75058a3242166c2ef1482290c13f82b11766077401481b309e2174c2228bf7059a0514295c16f18410b361588bb300be01740ee80e50056148c30c852b19320dcc64a844f0bd90ac60ee8a4114860ac47d98c8d05960b3463a81e503be327c7f98c5c9f670ac47fa8a411486078c0f481f118ea317464f82d51ff50ac60ee8fb3191a04ec15882f89ffb007400b83971ba53ece0f48c5d03e2327c5208a4303ba00a40f18c7503ae142477b85df1f653fee7d98ef69ff3184477b4ff581de0ac407a8d4c85633fec64f8ff503ba290452182b1059617dc63a8ff303be3172158cff501ee290452182b118ea077c7fc8c5c856304ec7fd8c9f1fea03bc07a81dd1482290c2848ff305613fee7fa80f71482290c0f581f118ba32347fcc5ef05253fd60ee80291fea327c0f281f118ea3e1c6464ff59482290c7fa85df1ded3fde0598b369feb03bc07a85b50c060ab27f9c0f700523bdc1498ed49fe3075c63a4fef966e3fb60b88bf69fd70d3c6494fe986660e3c1a74fe78732123a7f1c1571fc6326a7f2c0c90792026a7f1c15315b62fdc06483cb1fc3021404d4fdf86fa0d7a7eec20500fd3f6e0a38fd981a6061a7ebc15315b53f561658fd383ee0be27e8cef702313f3e077811885930b2415f85d29a8f07fc6a342a183c6077c64682a118b93b760248edc8547005c00e807e85270a8c14985d29f9b0f3c04d4fcb873a038421c4fc9866a0d427e3c5f10bde0dca7e2c109052a0a942e94fc38b0214427e0c12b1d990236045808d0abd3b3e1cd8ece9e6307cc7984655806619527dfc033025e0e2432a4fbd866213fc1b04fbb8072036403f4fb987fa10142af4de18bce0b946e486349bbf0cdc1aa48ed9bc2377c48b84b511d937866f08dde847f1024207855e846b08d411f855e9f6f03a477043d981ba0f6404680a29f6b03a41448100813b087c04e422980e601ec2b684388443088429a82289f6713c46ae4fb1808e0e0427f864f1bd71a2c0e14483825e03fc6f5848288d311a407b81189f5f10341b74d3780ee34da7d6c1d51f5700940584fa983be06240d24fa78ada0fc27d2c38f081a39027d1c23903aa009405a4fa1806e0e1467d49af934213fc4d74f9f889e275a7cec4e5123d3e6e520832514a93e664b784cd12e13e5e54084cd14f93e564f584cd13d13e4e1778f629f2301340278ec09f1f02fc4c74f8d933a04bc5044f8b8cbe) (q (ReplayFast.packedGroup 6 0x124150866f19f63b741d08c20837f06cc03a805d0046118459b80b307ea06fc62e81ff193e13fc1b286dd0d2a14720dfc461166e06cc03a80230166081c2018c9708da32341fa82a1034a2ecc0778b6f00fa03940158289020219a433786d70d1206fc7d48c9309c60d4a103c46d191a0a840d28bb301de2dbc5fb81b3040e07fc62e8fb50366081c0ff8c5d034a2ecc0778b6f08da32341448461166e01d401180b3016216141fa835900fa00ac5208a430cd219bc36b868906be3ea419884e3192632441a88245076213b4209420788da118459b81b300ea008c05983f503720a840d28bb301de2dbc02e80e50052327c10384ff06ca1b6436e866b0d2a0404143851b09c606d2236c461166e008c0d98075016208ac05983f500ba07f41028c5d193e0624776446187423fb461043a1854a06ca1a4c3e101450a860d28bb301de2dbc5208a43025e04b464c82a1191906ee05980b107ea08ac77641a5834a11340d9807d00f206ec2478c9885630dbc7e1837283772fdc0d28c9d089e325401581b300fa11347d78ffe834b06945fb817503763b3c59b42a580f201d40c341a5992e0694091812702522dbc6468c991486290415841a597ee06940ddc1b300ea008c0ba8ff6834b0fd40d28c9317ee06cc03a807d004600ac5208a4302ea2cdc64e8c910162104423041a5834a2fdc022805d01ca00dc0dd8679074204420d2c1a516de183c61080c91fad06fe1988fde834b06940d98075004602cc7fd41a5806601140d9805d005611b434481bf037633ec649838b193e07e40ff820518ea31746468189051206942718ff2837f2fdc23686db0d260fd40618b3700b606cc03a805d00460a940588c91192a08ac12383491fbe31d400881be88db03947c24461848a306a1d0c045036601d402e802302ea0a9459b8c9501620df4396834982160d9437a8c751c5e13fc1028c9e868f06240df41bb806e0e0c67d41b3837603bc5fb8bb3036614aa168c39300fd0a4e1bc838b06fa327c64a8a4114860e0c1c48c9305a232620d9c1bb027e06cc14982a285a313bc23085d285272fdc0778bb301a63ffa0d9c1b3192e06ec0148379052632641d083930732327c64a8c93066204140ab81531fc6326c56d865f07961b2c3388346856318143088d5a852701dc0dd80ef17662fdc0118293192a0a960ba82b0852706ec0778bb302520de403b81b3192e2fdc07280230052113c1528c930736327c14986d70cea04440ba82b5166e1b3c05983f506c90a960778bb3089e0de403b802306620a4c36b85b506bd0a4e32d8fe2836706ec09f80ef1766007400b82a501c23ff464c807f192604a41bc839f0722327c64a844f06620a4c36681b2852706ec0778bb301ca00a436b867506c6044415a86ce836706ec014834909c6139462e8105036506ee02e80e5003a005c5b781bb193e11b41498c99071a379c76a86030272142464b80e100fe0e441688c948a13379c30181391daa06ec64f829319320e342368b6f00ba039400e80170caa03fc02480430002001c3378c95166e198436980d300fe0e3c6498fe50a120d12301ced51bce06ec64f8293193211b45b780e51842180c64b84cd1de637b46494ef3871a017407286550092010c64a8b37193a11bc7d2460382ce2dbc76a81bb193e0a4c64c838d08da0174072802301ba19540248043192a180c59b4edd819a02fc0628c97166e3d5456d4ed58176379c00e80171daa01fc09c8c21019a02fc0628c97166e2b6c7aa8c9c9dab02ec03d8ed5192e03348034ed580f6008c76a8adb017632747aa8b37017e401a76ac0bb017a2cdc0598ecf88063272765c39108020dba32bcc9d08de195a6f3c1bb193e0a4c64c838d08da2dbc02e80e500562ecc02286551bce11342278c9d192a195e32b8391192e03240618adb166e10347614de7871a06726c4c0e503391cb635280608deb091c64846cf89fa13fc7f846738786026a338c4e309ca06cc62e465786de0ffc7d78c9701862cda306c0d70c050a4e1498c210c1a2ecc307c16f17ed18365208a43027a324464e845f023a0b4c3048ef6890b18242fe8ef6852711b40dd8c9f16de007400b8147054a325c2428bb3008a183464a829300fe034c7fd429381ca0e64649860f01922b6c1498ee08c1f0e2c02e80e50ca9183664e8393028e116c2474485828e121464a83930bdb118c247448597ee06ec64f82a5192e051c2368b6f0066017400e80170056121464983991f7601fc56d80bb010a3b7432f809b07860d3a242c04917ee0e2c019805d090a2b6c04280c91bc63f92242cbf705263eda236cb6f024604bc0968bb319320b3464642a5873a0a92166ca4114860a863028ff885270f1c23641bb96de007415081bb025604bc6108293193106ee0dd80e516de03fc33986cf054200ac3078c9307360b34244848506fe0e242268c95192e17b41f08eca859b183c649839b05420b345b7805d01ca00ac3068fbf192e0f8429483508c1b1834150460f96de039407f86730d9e19bc15082cd00ba3e846f3860d8c1a326c0c2815b184118362638599192d106e21b835085432dbc20d8adb16de039400e801701fe0a8405d805b018a032405e8c21192e2cdc1cf82a500fe326409c860f0c1a3252307cbb30ce61b3c22784868c1b008c301c40101650a8656d80e516de) (ReplayFast.packedGroup 6 0xdac19f449b841a126a6f3cef7023d1bc66f386f0a027188c1068541874e1502808c89505b9403e59b83e89c4b00ac0148e249d7f15dc1078ebea01b34d4388500b86de105a7fdc57f0c4a15b47fd4f27896e3c9a804c1cb05b138663228d168a0b15c42824ddf841a159c70c43a386aa0e8a64ac1f5192913e606980b284ff09f413f4335866a377c25541ab89f206aa803c2970ba540162ae84a8a00715c439640a784b2029a36cc57b0a421b646954ff98afa10bc2d0453d9b523fe425445378a7a14da6cdc57f1b3540062b38e489fff0e6c7a94ffd83ea09927aec47908ee17242e68445088601447ae4f2b862e3caa7fdc3b5096e396c6d48ff9888e11247aecf5d0abd3b562b6842f1da91ab621783b107d90bb635686c4855b09cc08382ed05593fde1cc835689f300fc01e84fa835706ac27c4ff5876a0fba78ec625042a3c727f8c14102113fbe10a8db0844b159c6db8259041608943a04fed8e7e36da7f5c57f06453f8e2fc8c9a9fbf08ac1914fd79b6e36cc68f4fcf8aaa174a7e2c5f10bbe09d464d8db084f309dc13c4fc38a12174a7dfc5df04e60bbc6ab82af020e3f3a7dec3bb094d0d9e2f883669f7717cc2ef82ef0c353c062dd8f009b6309d46d84fb58716194a6b1c3851ac53ece2f7850e8b7b16f42e2861a9f6336cc6db4faf82ea2d327d4c2e505193e960cd82228a2f013c02885169f4701f40ea4fa1831a0752683c5e10a011a2e1068d068a7f1a2c29f4f5d842e084c0174e838bbe3a0a674c5ff19d13cd622085d28dff1bfc69a849884ff09fc0174f2f8b0a0eec2af4ef986a60faa779c5850825089634e82249ddb37f40b44edd87320d3a33dc0a1013e02c227cc67b09f20e6c1a74ed587620fba767c5490b4135262b68d489d9301e403982649d8f036c05145418ad215025dec20104c92cfe5de8173167d3b1610a83109d6b3ca46c083129a3b178468e4eaf8be211e2755c5430aa20fa219ac33506a93a8e1cc83529c6b17bc2884d1d8ade34ac68e84f8835706ac017429386360a4a712ce251c6a0d3a742c335069d394e729830e9cef050c0844dd58aa6155c2ae8dd49ceb04f408c4e59867a112a6cecd9d0aba129a720c24d1b5609526aacd5517f211fa71ace2500fa0e6c0d784f89c5f3ca46c083149a3b06ac68e4e2589f63cbc0d74de78e3214126e9c13b0231371e2f38d031a6a18d429d8d709b0715842eb84e884f3174413c8d830955128e25184a5094e11241e0802e8947111c1df84a29b7f3bc40d84d8984b2082c7124731841e385c6d98d708b5718b439c8d350bce35c429d8e488a73052c6cb86390a7614e42d587309abf18b4393c7270df9353e68b87271d11351613d83128d3f1a7c3a24d1f84d63c22280c6271ced136626c85008e5b187c396419d825e0672685c1e51f6133a60a08fc4993f1374742442b826610aa64dc6271c690cee028833a8937179c24d45af893a368a29bc5370b5d11860268460993304b47da409d818e027264bc3871f79325606a8fa281ff04ac07f4c9383d23be2646c39b1d8d31d62018cfe826f04dc7e7489783be225a62ec2ef1d6930861c88ec8983717dc7514bf7817a3b125d9c1fb03612dbe0618eaa96d7033c5b54b4b82763aba281c5e30a051c4e0fa87128cb7034432d4b37871e3cd256dc3991ea5290e1c78e4092230e3c6af4895807a353a24dc49b1ae11cb626c8d0b1b19142613c85088deb36fc18946db876a12dc25346d99fd2143a367c8350ace248a366c5310a6a3afa365c5f70a2d1a4e1008dc68cf30d4401380a28ce303ac088465b81123b0c2c280b08a2b17d428a4657808a04a43294611835e39d40d84249842e092471c460f8afa16842a484188c0b161420b460381d204bc07f4601806e1b2c3298007068917b601083528b6b17c423f452b81ae02d228dc3c31fd1142613b802e89df100c06b843889db15f41d8846d8ada157a230c1391ba50f463138e58874315b41d88e1f046a0dbe06a872a86cb0e9c1e8435f87220dc21a4c52307c90d0e3a98d968543129c254844109890a4e13d8d44840f347c26941bf969633b41fb8ce8836704ec1638116834b0d3c7f48335082501765208a43034a2ecc02e84851931017602e837f040e325202ec2a1034a2ecc0778b6f036601e403a805d01ca06fc64a8049193a195476e9006837f0a840d28bb301de2dbc02e80e5052606fc59b80430ca906fe01581b300fa06fc2268faf19390a4e01581a50cae2eca0dfc2a1034a2ecc0778b6f006606cc02e80e5005606fc64a82070526327c0fc81ff040a31d462e8c8d008e0a24080866f0cae33ea166c65d1fc10a4e0d28bb3052632640778b6f037e325410382a11b110a9e2728910852714640df8c95034a2ecc0778b6f036601f40158a4114860b342318c8d06de0dcc7e385811dee144468485dd0bbe07cc6498c5d09ca0a2444a4207834a2ecc0d9807900fa081c64f838d0bda3262103c02b034a2ecc07b80f50526325c02d82a101de2dbc5fb81b300ea039401181f903fe081463a8c5d191a0a241038c99020219bc33086891f520d0c7f0838515b60d246494207834a0a9a0dfc1a5176603d407b8a41148606fc1bf83811932180464f41bf993a06945d980ef16de0a840d981bf18ea07cc62e81f7191a2fdc7da81a5176603bc5b7803300ba)))) (q (q (ReplayFast.packedGroup 6 0x186a275c32f09d616642cf8f4489d71664508432f8b8213742dc8519125e0cbc30d84812112181420f87d509d620444a48e170e8611f426948118b7214642e0861b09d60e742e085cf09b613840d8889500ea01e416e88e5030e3d32275c19b0b8214642dc861b073a167c2eb85611c2e1d046fb84eb006e0e1c2e085cf09b6137427081b1112a077416e88e5108e204428e89490dbe06140c18060908f211c1928a4909fe28a2423ca2b09fe296a3eac5c10b72146419786050c363c1c3ea48039096211c2588f408fab17042dc8519065e18142cf90890c362b6c7a18f5f064a1db650a84e5148d181684485c10b721464197861b0a9a15142d08ec1027a1db4472907f15b615342a285190b423e442aa85cf09ba138443a81f503aa098c840807f0c0a41543c98ead10061dac3ea819f0f8e108451048759e8614647b982b51b7621d2472c4dd09be118c1b9476d8b82146419785b90c3615342a285a11d8204f484482b509ba138403b807d06f20e641c9876d0e26061c83f8f4310eb07c47ba8f5f0262202c02388751442287c06684ff1ea121d62728189151a2a2c0668d0a9017284c2728a308edb136c27081b10ed91df625a88f68edb286c2728a788837159425a863086cb170428c85b90c36136c4a39083083e136c24084d30e1619146db884c865f14642a2854d065e24bc84485a105c6385c3b6841b0fea0d9220dc03f08350d9647285190a8a153419785a105c624bc3b682f1086e23e41b2476d8a9a155c713880b0efa09643b643658e821a7447285190a8a153419782ef1f2642242d0841f05c624bc178843301c2035c7af83651c52060443a889f1b12212a1b2c18106c923e62568da911f123962a685450a320cbc2d0839700ee3e4c8448d411ebe060449243658e7e1aa43a086e10ac2227c472890b11f609ac79d8364a113136c494441b89b6137c1cb841b05e1421e1cb8f529017136c705880a865f0bbc497825705c60cbc705ce0b1c2d0cbe26d88a3109a17646db87450c96420c19750499b6e1a7c6c44ec18b82173c26e84e105b61c4c7604dd7a092375a7afcf5f13e93de67bc89fc9bd30c5418c4979944e087c4bc493b92a2067c42948f991f212c46f448f9927612d447c505f8aaa151482f499793ae27cc0ba8996851709ac145508582b60fa2841c181128d42062e085cf047608e416c4f9b9f3627f283fc4db09c22eca83ec5cf0aae0c4a83dc4db09c207fa83cca2509ca2a4283bc3ef06a9378e501896b13ce03140958de28e9315342ab87491b0d291652b8a45064a27fa365c58106da1b2a714c57f1c5141d606f8bbc9b970e746e5507387360692838c29f05f141be296852f00fd2d366788b4d07ee33aa2dac051009a11042da4da780d2019c2474c4d8afa014402583b11b4d311e0b98c4707ee3132836c393073a104a805c57d0776189480585a0a0d714947d94d47807a351a3a3c20b0e8d0ae62f382b888ff0134028847e9aab17146aa50698be23cd2833c2350e551c5e077871685a3014416843e187620f8419984168e5b060469745a38aee168a2b4c571041a15a43964e6d9cda02c2832c1711681418e1c88372a0c3169c3164fc38bbe18942aa83c11f853f3e3128fcf0955414e22384490a92414a82fc09f07e11c9626b85610e4a385a82ec7411bee3a322d5c5d70b5518de10685a38c6e168c2d38ebc8b4718d42d18636a0b71c0c3a887051b72064a0ffc1ff03614166140821906291936697864d1a2d36d62bb8da5209e1b142d18db4a0af087c4ae4f358c4a3cd282ac5df007a00ec157505387820ed40d550278762409a24ac14b092941463268e0c9bf7376c6fd8e0ca09f36dc3268da48e6b135c39a504d87d205941f6504b9b720bf2824c0d504723ff23e7c7cf07ca1e72823c57d0825089e11380c7044541160f48d828e6b158c39a500586d6104a771d0051b6121be43783e511813a7668181929c1f363446c4c1ba03e0db47268c1b022a36420c9cd970c7214ec0c94495892a16c474e46f180ee3b8a33dc42f076215f470f84130cf62cdc35646b59c1e319a344c6890d69115637884548e1b060438650438afe3522820c3bb09551c863a187209caf060472b45058092011c282503f8ada366a81ecec91b753d467a8851c9cbb060472e503b896e346a737c4131c7b0e4c1b94d31830234c2324c5f10c35125e32484971cde365c38185a30a6238f281cc5d71b6d3f761cf8fdca06f14647464e4f8962393a81ac4c108250dbe06a836f0afa02da819c11d022e17c477b5031873200fc02580d50d2503f609780e901f940be12b8220a05b0ec421783e8821304240b34e5f842a397a6f9cd831be6393a6f1cde31f0140ae07386549f633ec46ed4d9b8c4e366a797c6251e5d35263128d488a0b178c28246ad8ada1ab2746c5631d19141e0238506837707940dd502982561952813c42f082540960398438a03f17d480f502386660d42788c57d082d15062ba85409d8f16841f485191e2139f62be8e7c8a7337f476383bd08310c061808d130a7140862bf824ea03f0db423f501d8aee4072288c5f50b06144280ec57510c5144e2bd8512a033027c1db83ee8bc315ac0d5c5e1035514862bd85f50a42143a683c2751a0d007600e901881eb03d408f501b8aa2093a80cc0670211405e1008d52a02b) (q (ReplayFast.packedGroup 6 0x69e26e84e103ea075a076c94f034e0d9407682e505cd03b61b284db129e03b40d3907f04ae275c1938a170d8e0b9c84186451c2e24ea1b2c94f01da069c26d85c113ae16e42cd861b062e095c19586c70c8a0d9417289fb09ab051c6dd43659152385c45141a7929e03b44eb85c10b72167c2cd861b06322b6c83f89d70b9e16e4157855509b615140b1904d1b5223b455b90792106212c50540ed865e1cc40d3885b063e253c0768731034e0d942ab854d13ae0b9c197855509b615142708317103e228c0da85670bae385c3a087451bee192c6c184e70656087c1a084d51c4e093c3098605209a37f447c890b02ba25ca26ac5c10b72284430d84eb1dc9069e4eb80ed06ca1534398894f0b82155426d85450b7214640d3861b0902168420f85b3062e228c44f8e170e8611f426a84ad09623c7444e45b3834e03b44a782e7862e21d20d3c94f0e6203b419789d70b661a340d382e7102d1a3628c89d70b8216e44298f74834f275c18c8855065e16cc28c85c109b616e40d38851147e07c430d8adb0eda291c1c388091a5206144a341a78a32275c2e085b90c362b6c0aa851909b6305c4de89f913ea280c40483870d1a069c12e8d288d1b1a3436f851e90fb41543c94851864a032c0f7817b10a20c6442ac9d7065e173c2dc85b3055d214e56d861a90a3170428c89d70b72186c56d89d714b20e1c0b1815f1e8225944f080851f9a0f3c426c6010cbd19364df8175130116ce2ab854d09ba16ca1b2c0ed1152155c2a68731129e0cbc26e831706ca16ce69f863c86cb253c07688a9062e275c197884b063e2912076c9d709b6138414380ed12a206d4718885281db0d9407689d705ca299a1b2c5c101da275c2dc861b0a9a15142d085d904d20b941b28e170e7e1aa479d8adb14b10d964eb836481db21541438f570a32184c2ec861d04d2275c26d82e510a2278450b8a5f0c9a21342b08e170e821cfc3a28df70d5216cc32584e7051a03b47068dec8c9b067c841864c90f3417470b485b8a9a155c1268e27150d0bfe0a584b105fd215617289d7065e205e18f8a568e631cc44a7885b062e205c26d887913ae13840da8e3110a9216e398887d09b621e42eb885b1f62205a713c4dd09c2254e0fc81d6929f29a483e832f063d229e18f82548e631374270832f0456076c714831d145a06f44a984dd065e138411581db1c520c7451684db037a253c3988e2690a3137426d894f0b9e155c18989d7062e229c4288e3185ca067c50b4e29865e08ac2ab85cf06460c52713c8d9037a216a6ffc07b00fa0be24d7c9af13752a666ff8a989beb37d4502446788ce0e341c58aa288cf119c5584e1389b6137c7a54dff955213fc51a4df593ee13fc5084dd787860d52685c4e109b606c2559c387071a2a3a52dc14120e1294e26e84e11e6528ae1b88a8a943f2a2c2728a1e945336a44764a1389b6138475c49d785c6136c4948925125e414470b49bd9ebe28424bccf6713bd211e20184c4854704ec15181b28efb3a348068d1e8dc325ac1e58a8c89d715342a285a114a6136c270807501ba06c44bc432f865e24ba1e9c54d0a8a37d2197c847012a00e4275854d09b615144de832f05de275c2d080dd12521fe449285611c2e0bc43a0843508621b843be88f707a624124ebc0db13ae0c62197c32f14ed275e74b8bbc937b1854275499792ce29ac1e48a6e908f0cbc275884705de0c6430a8a76908f211c275832f0aae173c18a82c70c2a25fe4eb816f13e5242e4ae89f9043e27d2423c5570b9e0c4c27585570b9e242c18a82c71a8201ac0328846921713ac19786151421211e2e085cd0b9e171c2dc81551c6e20460698d40900708b40bc474993be278419289d889d7136c19784eb0e92211c7cd85cf0b72265c1578811012a242c0b28da91005242e18c8e97121625fc4a8869b10f925fe68b85d90e8208946fb8e8d10f1242e45188a910aa175c112481189d6173c2dc832f0e92211c4cb82af1f36136c26e8319107a20444bf89f9142a268c1448a451146229c454831b1c2e242c42a874102e215cc6b68746932f3e6c0b1815f1b52265c401c80310a5265e7a085550a8a20444bf8a5312c616641f78a4b079623da4bfc32520ae27d24a4c9bd12fe05cc4ec41d583f20752485c9db13be087c4ad4847865e211c2758f910b82173c2dc890b06324154157810502be38c48408dd692173a5c6ff8ec10e9213ac7c8832f0aae173c18b8315129209946d780db1c6203bc2cd890a9293080c6b2890b94223d1c43ac181113d212e2e785b90632055415748478b3629da3a4c7491d8204e46dd4749908e212c7c885c10b9e21d416d8139030e01dc03a806b0e9121d6423884b09d6155c2dc85cf05563e4419782cf06260c8412389970b3221d4709879290eb15142aa85cd10ea054c0ab84a907de23ee4768a7290eb16e42e782ab0b8217342e38e1101f238dc4548d7b013e056c47c8a72909717042a685570b9e0b6416e8139030e034c12783130641211e27588470aae173c2dc884b02aa0abc6f4484b8b9e16e40aa82af06320c6c1528d86908f3e442e085550b9e151416e8139030e01ac07080d301b205746d48e3107de045426088ed1565204651f8a17043e25923eac1e903da2852275c4eb0a9a151483d907f0b4113ae3028f0709d518162e085b90b32) (ReplayFast.packedGroup 6 0x17042dc861a8737048c815435ba10e281a043c2cb14a5020e01d837d010e071450580c309b6137c1aa83c307ce2574041809b0cc61b0421441c580761bc47a94087883e0df4061804300761514256808713b207040a9899b015240647a9803f09b6138426f806900fa0e6c1cc802f036227cc4f580e513b604bc0f586548383155426d854509be41da043c4ad0aaa0d642a680a5083e105c2e684a9010e070425888fc838315541ac854d014a107c20b89028153136c26f8354810f136c26f8dd706fa030c04384270dce1994054822b0dd219b420f85570b9e2b6c0e08313064229a20e0c4ad0aaa136c2a284df20ee0564504860302be2672088c5610bae363a080c4db166d02661c988e4807702644d6803b02c629aa01dc099135a040407781c506b616b45488da9007504064e58111152202644d681c10202216a2d6c5c10b9a0134028847a86b70714549845f1396216c0e28a9308be272c0888a91013226b42aa85cd095204062aa8545020100ee01d8d7b20be23b2151c5ad1255071604c89ad026e272c0888da9013226b409b89cb02222a442aa8545038a280c080c1530201071604c89ad026e21544e54111813204444d641c1813226b46d4811182ae216a080c3f111d903ee0258e7281c7137426f9062813302640718a5903da07a41ad40998132038c52c812d01f6272c07381c102020a8c08841c181c6296426d84e1050e0712088c0e7008a2a340718a59025a00cc26e84df0cd219bc33a8cfb06f23dcc1be8a8b06e6113408882b5056e389c51840fb81f619bc0718a59025a136c27081c1143a279c0748101050e06d20e0c0fb0cde038c52c8c9913cd03ee04c82a301f505260fa82391b0d03ee04c8a8d01f6038c52c812d006617042dc8cfb00922a2c0a48393072a186a0a4c03301322a3407d80e314b204b467d80431312012454584dd09be0dc42068a9281f70de41c4837d0eda2a3a04cc0e314b204b407d80330b9e16e40a489e701d2026414382af020241fc3378a470b66262402180c119f60c9450180e1030e051c09c81c08b67038c07d85cf0b720264157907f148e296426d84e101ae0c94501818700f206c204cc0e314b20264501859f0b6502660718a590d120262275c139030d026630c8a1d13ce03a40718a59025a13ac080866f0cc2291c36f896b043e026230cc4db09c206d204cc085018e0262275c0e314b2136c27081c5851206d450e414983e207b454b859d148d038e071865d13ce07144b584eb0292291a275c0c70c323dfa0a4c85113ce07144b5814901c619747c086190b3e291a0e2c6df1406279c34681491eaa2a4a0a4c033029228c402382a309d6291c0f08667140604ac33b822b045a26247c18667029228c42758a4703c2011c0e2803312d618646f14677838a3ba430c8a6b12d615542a2904d1bfa19da346c1711311199e2758a4701c60a8c32e85550a8a199c4b5815b15220fa451446678c323dfc4f3461989b6138410f889c89d7199c30c84eb1405186630c8677931205c44f346678c32262453589e702b205c4501464d81d2193230cc2011b5e29e2275ca6b12d6038c151865d02ba279c54886e11fc10a8e54680c3019203344c4896b0d1a280a071c0e30293294c1628a7881c705244b580391462038c4e58123102e00cc02382a30c8603ec2e685cf14f2214c52380c11312012c0448f768547137426f8379038a070430c8a9707022a2c1b883ff152507061bc85c10b9e171c26e85b909d62a3a0a4ca3101c6272c0918817008e00cc2e085cf0b8e13742dc82a3038201ec0a48145151e280c0628643038a13ae1bf8f5b09d50a8e05d8643038a035c070889e838b24ec54641c181c621d44e540e38cce29e447c8677148e0a8c1bc807101c6080409d81c505f2013451880470d2200cc26d84e1176628740c481df038241bc54b84ff15160e4c1c88a8f151a04bc45186428547038c10082a281c7137426f807701aa038c06d8989151a25ac5fb83f507ee28aa33bc13b1462011c019854d0aae137426f825703c22024127884b0cee01dc05680d301ae0dc45018a8d151604ac7b246778276212c51881e1008e00cc4548a03025619dc32148a98276061a425c0bb0196061c5014809909602ec06380c112d6307c4c44677901219da425ca310066185454b88091152212a49dc3891ee6186454748f994f207147ef48a9825e185c54748a38b9e136c27085b9019a0324501896b1766350a0e2c1c5058e29e244eceb91439205e0f286778c2a2a5a1adca1d20fe291a0e2c2b51462011c3488677006617042e785c709ba16e44e582e10246039c088844d10a6291c0f0889d10ea01dc05d88170676190c4c48a8b045a0d6c0e2489f931205cc501489d8246039c088844d0b82173c2e384dd0b7201ec0a4833b151e3b6454548178b82173c2e384dd0b7201dc05d80d70676205c3214875830e216e501885582de279a429c20110a636bc4c4485382e621467588a029097011c0f286428d13166c4258dba83430bac34481a090970b8c2e085b9103f051c30d4817951a0df4545480986f22acc1c0876d91ca2a2a398c23b183d1b7e0ac8a6a8d1b15542a290851bf9193609581008b670c9452344eb86762a2a273c6c91b190d9605f80cb13090cbe326816f02e225f2076c32f01da22fa173cf9713fd))) (q (q (ReplayFast.packedGroup 6 0x167402d899f13320a9c4dd405b94da039c02d40fb814a02f619789d880bf00342e685cf01f2025a02cc0a500b227e4504899d0182033c0738981140e0614502805b889e017a02cc00d0aaa17342e7815b095203e404b805900b6264422780fa80b7113406180c114962934071844f1491016602d80bd01f6030c0608a4b085a016207dc9851316119c7be40bd8b9a016c2e0835908f60164060897b01ce017c4c840978072138426f80fa80bf016c0ce4059949a268c52780e70906244c258890c801b029402b803b0202031c1b28663085a038c0068a4913f22714526844f00b2055c4d180e71dc2025c418405980760d042aa854507e21864527400d8cc60d9421680e3014a02ec01d834109b613742ce8667001a0ad40d38d41137e28245088df5140a113c32b400d8cce040405e80a5017600340a48d411301003633386630b3a0d9421680e3014a015c02d8059017600ec3348d41141227dc6fa8a050662113c1b1805f0dba00346f546698cce029405d8d41137d199e331859d06ca109a216c5c10b9a10b423d46638202031c05e80c9014a02ec2e785b9140e273c4c78a4b029228d46a08a5d1d820adc0c3813f136241fc1578a21051222021b2c663020203240528a07028e0d92331c0bb1dca198a332c03b068213944058f43056e2702331c101018e02942cf89f88caf24cc83f8f5e8c330f3c475446781c610b61c88f5a820304044b6897512b2256c05d817512d225540c2840d12de02dc067823b12c5040608080a512ba10b44aa846712de033c4b1814912c218644ab89590b9e16e40a2907f12ca3b044af82af05123dea30cc0a506ca2572233c975014a257421689550202015c02d8467078625644ab80e71dc200ea233c40312b2255c0738fcb12e2113c0ce442d814a257405d80c3018225bc4b181870b3a17042dc8145103d0d9605d8186820302944ae80bb027e061a052c0a5018a040405f89551ee225a411d8c7512e9029606683650202029405d873114f90d962cf810086bf013c0d386931d81061620084dd09be0d7a080c0cb06ca18640668a4b1eaa2942072c1dd03de07ac2164083818a3f046f78fe0807700ec56d803b1ffe020a054c4db09c228f45d98e02810702a407281e5084e020c08080a901ca07ac0c28426885b136c27081b11429061652982c51f26286a080c101138605bc4ee4101810e28f4043907f1c05039605481dd084e136c27081b11c06294c1628a86815300ec0728e1308ce020c26d84df02022a8c06680a91eda0d544b883c313d63f8433186c1085902a601d84db166e109c17186670cae04044b88083007603947098aa3019a119c33980a9078627ac7c58fe08203020c3328185010619942668427007603947098467020219cc09982e309b6137c7b6835513d2195c4b783c3059b0b3432146658076136c26f8dd700760394709808309b6137c33480e50076384c2338427020219cc041813305c6199432b86770c86018432e86c11fc2384c21689e88cef19cc041813305c6195c03086c10ced1996332803a8cef00ec709842d12dd195e01980350062195c4ab46738a0e021c4e646699eda3dc2333c03b01ca199626d84df1ed9195607486548203040401d465792be3dac4b240e58076136c26f8ff30076421c0724619819603144b1435b9d020c7a072c54d0aaa0d6c01d8f53071e105c6d484c3132603944f745078092011c519435b807636a47a9807701da020c21385cf07a62ef438e8f5906b6141c2d9c301122d141e26d84dd11b20444470435b91c607161808938815302a401d41bb8262297a072c171010502960668f8e813b2ac47cf8aa081070714041803b09b6137c4c08ff3210e284407289f503d600d4025803f09ba1384503838b014a2b6c50481bb13f20d6c067809d0d0e195c4df80ef1af60224485850703ee3e1a283c9f7112e0a1c6b2409d819e276432f86e9013a141c505409d89b6137c7b6835512ba0f0c042809c8a0f2b6c50484db09be131c6eb842c83772b6c2e085b90c36029402584df09c200fc503850701922574044802f01de26fc56d8a0901ca27d40a489f703120354508838b0402354c1c78a05089e06ea283c0e513ea05244fb818901aa029456d8a091422281c1c581eb006a012c01f85570b9e138426f85b312ba022401780ef137e04a428382b5056e27fc4fd820114b60c4c18f45b393ee011c4ec8a11140e0e2c4fa81eb006a136c26f80850b66190c32e867306a916ce56d8a09026a04a44fd89bf1aca0a7c4fe40a59422281c1c5899d014a257406483e70b6604b409789fb206228222d9c0e513ea05244fb8047142207ac01a84db09be190c32e89d91bae3f821f3c54d0a8a1682052c99d014a04bc2d940a5940e029406789f91f0608ec4ff40a589be136c1aa8a1101ca27d40f58035140e0e2c0528cfb0df20f9c56d8a0b071628242638488814b136c02480a48b672b6c504435b8b8216e4240861a81cb284c2d940838076020c0e280e48383158c6d640e589ba0fd44888a0507ee0d6a041c03b09b6020c0e280a5966e2812041c03b01060d6c84380a502a6055c0e040a59ffe421c554838106b229f44d885550a9a029420b84dd09c203943898a9909ba2402072caa9008602945258f7d03de16cc56d8aa3025e0e6c32a89cf01ca06ca2d9cadb084f) (ReplayFast.packedGroup 6 0x15e022805687f315b476343cd8a9637521d0c57d07410e9e30f8540802f15ac36c40018792180432f809b0002002c00b436f89e60cdc7f94363859636f2170c3c9012d0b6632286bb04d63b6c29a82fc81ef0b8416c80f71ba50d2600a8f191c5d0c0e2ab83148043012c0288021082a0c0c26083bb1e210c0e01083031a361f72181c7df06060d2425787be86931f7c0338065030e012c026818116590cc60b88b088607313401042af8fba12c43f841c78a86152420b40218ff2142c01087be8317039c0918ee080431f7c3e58575055e187c028804f0042012c03483c308420e9c1a8830306920fe45a48b45166626345a186e30dca13141e6833106f61a8c3a7844d0316386c7448d8d06c61a5c0e34349884201341a4838f03022e7a1a4c42106060f0c033806502e60dbc1a483cf030e31021b7c0650036028a1a4c06700ca061c56a43038096013423842af8fe211b4157878306061d2c3228d170eb50c0e02886fd1d1236343e8879f19ee1dca157c7df06de13ec1578349099615bc0338065098a0c0a1a4c2af0fbe019c0328521098a0d240c38c4e8a430dbc27d856e855f13ec23687f106de0abc262878700a217642c785210f8a3aa46c6458f8882349227dc7df0fe2012c02684b5084211c65e78b4700ce0194028858e88db1fc423885650fbe12d4236806700ca0144025804d09f610845e78b470b1f061c62344fb8f5a13ec31844718f961f7c1b7806700ca11c42b7c4411a4a1efa236c7df06de142c2c787bb0ade019c032846c8b1f09d43ef87f109b60dbc028804d096a163c2c884c50f9a33ac5eb85e5089e39722c8c5df20d1163e3f887df096a0dbc157856f898a1104771450b86de0ed4150446780a20134220846688e31314236c2af06920c0e0c3830288cf17c423d436f89860dbc3ef43c5979a0fdc5e8438f80ce01940c34349809601341a4436f80ce01940c387cb0096013415783030693132c5a4817317a10c0e028804b189e2cbc1fb8c48859b131c62742af80a2012c5a642a7846a0dba14ac5df055d0a3e30585ff1ded047609d84691da2045c08e84711ded0a2e00a8d611b3108be71680b7016610e4047857f08d9089e00a8fdc80d70e04035422580620b320a0c1f702820a5417c41c1870600dc06681310c8506f62f9861a812f03147f0407192521df44948563125e1fdc76d820d04d6067c2ed85630e821cfc39c8df70d3a1aa469a8d110446089c145828f06060e1c0f6812d0ca901be09d8e01206501b616382b30bbe40ca035c0351d41018e10b80af012500fe2b585291da500f66668ae50792331a00bc03707920e0c6f84015807e005c1a4877b007a0f0c3b5825900c60054403403d802e0d243bd803f0bbe01b4035806f00e21f1c01e8dcd00c609643b54063802e018c01f8287054e119c04b4063802e204a01fc0170f26005c409803f09ee005c1a4806d00d601bc038877b1b9a1dac2ec9048803309ac75f4017802e00640e08063041615dc12c82250c721d3c6b6822f03721e4470a8e05101a06f43d442258382005c2f38e090f51070603180190aee005c0e085e3101a0e3c70a8d8903721a643508df88383006403180170c721d3c34e8d89071d018e00b876680330d243ba4017807e13dc1a487750eba005c2b787e1041615dc285861f1c2e1c943a08df7044a0f146888784802f142c1e180151a5a0d243ba875d0fc207043d7401580c6005c00a80190bc115be2ec87848a1b15ec835450b8a161d72107c20f0b45142e28585df0f7a00f43f085d706921dd412c8ddf1c161ebc171827520a9142e1a487751a9e1e1227dc73909af34d474e449596d22ddc2668b7888cf0b8c70543e59bb636e43a986fc807b00f401f856f09f50e6e6e48d9686bf416c67e434986be38143fa87850fda1d7468b87410e7237dc6818d8d0fce0d241f290370fc10e3e01f84f710090d96022839a86bf0a9c01f84f70fc10a9e153875d20721fb2153c7391a061fd437e87a0833b08dc16e410189ae1cba07dc175174902f65f18b25173102ee7868494812f1e4c139887c80bf17e42ef82731e69016638a8d1e80af015c2b680571dd615ac02f809717a2011c5d880570ad622545d6805915920f243ac87c3043e13945db859117b1025e0238bb100ae15ac44a8bad00b22b2477583910b2e163c8118bb717b22f2410f84e50ec101660218b0b00b23e0a02fcbc900b70e3c8114059808e2ec402180591615015e0218b0b008e2ec402b8059848e2f1202bc0431616015c06b80d500ea011c5d88eeb00b20764286850b0b4101660218b0b00ae034c5d280d5176e011c5d88bc5058a0c945dc405780862c2c0238bb11dd627544e9805700b2103c3954059816a009c012808f012235447d1837080af010c585804717623bac4ea89d30486092411f80b28073324c32c8c98801b02940068039137e05644e44039801a00e4052815302be27f201cc00d014a17342e780f9012e02f42e685cf01f20164006803900ae02ec2aa815b02b212a402d80c3018204041ce805f0b3a0d7c07d817513d903ee01d834109ba0a8c47683c320be35ec02889af00a200ec0738ee114d9017e0ba89de80b7025c0ac898680b3003402f80fb02b2261c006805900be03ec0ac80c30202016c538410182ea27a202dc4e109b62ecc01d842d01c6)) (q (ReplayFast.packedGroup 6 0x207e0fb82c10329160e2c1881e909705bc602412382462d3c0938b5e80170f3c00545838196160a40fc583019e031c56a4817806600d40188abc9027304c0b78bd88e5326f448588368b2f1ca40f481f118dd03e607c8596901b303c0b78bd08edb01143b64809962605cc5c14807882a0ee41b947c5808a1f12081c0cb020513c627881028c0305bc605451d82561472278c0cf09e1002e3008807006e194c32f83cf1f9a002c6f848078cbe3bba0c8c191036a201627085d28fdb07a40f88c5e8f8b01240238bae8edb011c0218af88e53318c0f58cac8d87011436146d3809e07d403f44eb81a613aa361c04315ed19ae0198f6e824704b4095812317291956025876c817b02f436145838b0603140668adc8b072b440648c248a3b04c40928b528a3713fc430410396de2dac59c406b820601ac337434d9c2e175c1a645178b06145a23ac12b08e9143e10b8e39049d13c60608b2a890b05cc5c34479843e20da23ac12f02462e82231c12502662d5a1c9c4850231070633581c086fb15b481643458bba34aa003c12b1f82195433780070da60d1204bc47908ea0df43128aa71372033426684cb155e2ad41c9814309e205844f884b9091e25dc30986170786118c55c8a65012e015c09887c50cbd11e623a8479154e133430b8aae88f3299423c8475025600cc1be8aa7019a13342658aaf156a0e4c53a816512ee27c4287865f091e184c09e8ab900ae1f12287c2e10e52146c54a447988ea0df455384cd155e118c4ea816f13e111d623a8a0e86fb11e42ac854f082611d431285bf141e2a9c54f84cb019a2ad4402861714ca04c4309850f157207c425c83c306fa13c60198031137205844bb437d86fa01243278dcf0d2a0fdc28e899509fe325451d447988ea283c55384cd155d11d623a8aa709e211e455784c7156a057453a44f18fda18942ac854709e22ad23f6c6250ab2151c25c815b07d911e60a38fe688eb11e46dd87ed08f217242df847f0ab2153c2a388050b4211d429286e11222399c31288ed09722ad2402c54f0a8e1fd630985a08fdb1fb423cc5c90b7e04e40a384788fdb15642a78fd908311f9e2a2855507d91f8616781168537177c14d85d28fa31f443f081ef03c231f23f0c7d118e6079464747d183c607c40f68c788f9b0b7c05147c7827a0b423e2c1f11f691f0e11c81f503a51a5e13d86968a170a0c28547bd96462f840ba8b968d872e045f18173162102f605e817102de2bfa07dc00f01f605bc585400f97da03ec59740099bda002400786c280030e0c00047bb841a159c83082fc8f5f051407082268f5b177c80345eb8bd6365200ac04b00291ea60c781ae8f4315542a684168f3f12e42258e5902c20cdc1f64793804602c23c8c38b08511e1677b8f1a88a7370c19481250266114a07dc17101f51e0e5868bdf02e62df20ebc585206906560ca81d68ef7042c596816f02e62c623bacbfd16ba0a245f94773980a301c1e48acc8edb035403f476b8ed62b040668aba8ed703240628b628ecf0fd42618ba285af013402782d6832306440da44e589ca20da038c893107a01c446e4761987e13946194629971605cc58d45a589ca0e1c6944533848a38b42af44938a6616943148492892f052c24b475d8e0615e239dc2770361150613a85408e3702e405b802500ea074a36fc26b05f91b5e1df86de89a3134439d86308ca300a4225436180e60be20e1c5e704da371c36687390c61004627f851d0e361b5c32883610022070a080c26b02011d6e31a8d131a1d1d6614e81ae8e63087c7c0472f866e0d4a394c0c91fc11c9668286fc8d873f941e486c28e47013c0c684a28e2b136c2ee85d28e1f15e431c8d970e063a6237cc1f120891b660a18fe68d7f07ec15545798af21d443a184b11d2515e635f87510af11afe36c86bf0ea2363443d88d90dfa1bd674b88c48af334ec31c8d970dfa17942bc46bf8ea21afc74546d98ea23a22365c48108a115e62bb852510de1ae480e8d6f116114862bc85208bef07cc7d0453f820e0a521cfc08d0145073e2fb85810a2e1b2c1b68e8f039e07e429f8657077a393420e839f01ae2fac03f453f9d1e1b2c0fc81cf06da17dc2c085170db211d480f8115027a168c00a841c83bf011c29f81de8de315ac29485a08dd317f437146e783fa0be2371cd5b1ced01b609d806c802b00546e546e1802a41ba36fc0151f850b4600a82d08dbb005471746d9802a306a351c0151cf91a8600a8d068d33005475a427f802a09fa29ec0150a791a5e00a8fe28d2700547fd4691802a3d72346c0151f891a2600a8f2a8d0f005468e44a3802a128a13cc01504f1118600a84608cef005437a4509802a1422334c0151e51199e00a8f188cc700546c045af802a16ba280c0150a01195e00a8e328c3f005464d461d802a38da178c01505e1186600a870e8bc3005439445ab802a368a2d1c0151b21167600a8d7e8b2f00546bd4591802a1c8a2b7c0151a9500be00a802e80ff005403f4255842a189c7208255049a02442ca871d0b9e0a9a2a0c317055514ee2e685c30b9216ec6f345358a6a14ec72345218c3a1c92285c5d11aa90f362ad83cc80d7012403544fb8c4e397a1a3c5610b55018e1de806283bf077c1a344f388864052156c5df055911c62ef8e6287a3177c1e8446d8bbe3c0a155c5df0555) (ReplayFast.packedGroup 6 0x28945058597156e298438980a5026228e402385a4854301ac076870b053301ac3b380ec84071ca4528832514c507ee25b8da880d7122c0358203054217c43128efd03f60a6422d850d124a248c48f811112410a6615085b505420a642f8853883f700fc0fd871c8533080c14c82a18542080c49289230d9e245c2f8862f11fe1ae44908d8f1b1a17546bb861f11dd0a8610182a085ff36e41a142a1922e249418088d4840717c417f820308820f44313806b1dfa1fb426a866308ba0a842a484570c121b8a22ec20305fe198c313806b093e18242c58595128e1172331c2ff0be216d429cc6630c123cd2101c06b05fe135431386090b3e162c2ca88891196008410188cd0be2187c18b86270dc614e40b4420389aa0c5c246848b040525160c08c3c919b117414086a385060c2435148cb85fe1824444806b09aa0c5c24685f1091612e430f82038986080c007461f8c4e13b462683090c3d2226313848d08b225523d6c1810e491d86210848485ff01ac17f84d504ae0c64385805f063e06041958c3d0d8e1b1425d86451a063454466470b84ae12043b084cf11a62094258870b19f11d8648d86298602236a17fc945090224bc46e82ff1239098e130826300fd133e0c084d71af9081e0ae8cd480d7232c22085f1090201ac1e88207124a248c367888d0bb218b46c787391242340c35c8d3b11fd081e2f8844107a23bf43f684cf0302081c3148889105623a468b84b51ca918a60c08d3b12221d2c4438e191051081e0c0890311ea34ec2108206899f24bc47b8977120901ae465806b0533249446a89230532346447f42998d9e15d431b883480d7232c68c88cb128a06042678629091a232c4b284410c4a17c46118c3d0c12184c30b845f08b63cd46148b99186a049c61f8319050e1eb414c803f18322d847fb876100d6097441b496582ba3c143fa82a0899f06042208965099e116c68184d70a1a383a4a2c9451a3224124a2c181125e244477e88f69223159425a842109a11c260cd803f1289133e2408709099e12b469248cd9a06135c69d88cc8feb15242a887f49197232c47ec8fd0af312042bc89170302244437e8e89116e3a5c4334911922e246c3a587510c8a11f44c984ce8af315e4491862f11fe1ae44c28921131223ba317c92312f634ec3a583170c8a3bec68b888c8af312342458481030215e423e8cf909a612b44a488ed096218bc20f83b30ada34ec41d85a10e9e15fc6b680a710d523f62408925123a24bc2588cf9107a1c2e38586450e0d232e4ca87678ece16cc46a4767891a122c24088cb11a61f740c084d70e12133c26984ad11da107c4c2876711f9232e18088db131e232a3b3c3f50ada0ecc80c85a10af615fc7558321017224443b3499589022374492891d125e0bfe25882ff0b4e395a317c8ed0962261448144938c62124c3174993862e3bec68b888a931f12c44bd498d8afa3b3c20948cb91a6232c35c898511b223244c4cd771b192616309897e876715b429486e1086e02841d9497f8ada3fe24bec2f500fd25ee6998d230c5d1c96172872492ef159425a8421030213424b6c5e31cb925ae3a5870e9103158441b47ed8fda346a38ec03f0bba13dc14b8e4a8bdb14a42f686e08da725fc508423581aa38ac11a43b387660fba22bc4c302d2115c44082a08a2330f48328c0a840703546d5873704061b4c013851106e20c64285871c87670ecc77c4969888212aa4b2c4411e4d08ce119823d0abd258e82684b892bf3954318495b8a8e15641f64629863e017c18c40fb81f62ca45ce817517cd03ee07d8b1502e62e1207dc17102de2c0a007c0fb0c52003a49dc3b11c551f460f581f10fa2357462d47ed9a3212e216dc27f05b50006064800081ef174407b434d8ac20d32285c27b0a15125e25884968487023c121451d8a3a24ea231c1ed0fd904ae09584628eb315f481344f383fa1d62181c5cf06050a2e1dc84f2844b0b5c14540fd806603f20f4c0c5044906860f481a08a7b189429e46778aba19da4acc21f17e5255e638821f15e12556748903292a323b47a0445788ae3494261494f90d221ac25888668a9f153c2ac841c92930abc3ef49478612157a0d2c399034924ee2aa854d083124ce5e68bd909fe2ec21e5c3cb19e22bbc1e48ce08487090c67a490b90c2329a1e5c3cb15d20f1c57643cb87960f3c66d40cd921603340658ca29217309c0678c4e817f033405f8b48920304ac5b848e191c2314a409c81318a921d643a8c2688970cdc225477b82b63aaa278c5b90b9e173430e432f865e2522081c10309e1077e0c481de890b1dec48081710909240658b816f160923e65988bef02ea2e9a472c23b0e6d102e205906690132c9c404817102de2c023c1c78311ca05c40b78afa91cb2c840ba8b929103154406dc0db073d1dee5cf8b2b02ea2fa2198c8810ef60cc459648e1982205bc5eb4297852e3912462c5d105b922a6606816f178d228e59f8c30913f2b6c44b43b7876e024a44ece2b0955225e2a2855507d11cee2a2855507e10aa66a6873b055103e62e785cd01f122063bd8b8890fb3e0c05e4875976e05bc5fd486f9a6e3b923d0c4030179080e10186548a3b3d3c3d041238a3a048a430cca1064a30f242dc18f03692156012808f1e7d214e0228b9e90a300cc01b8031157d20160d78ed71009))))) (q (q (q (ReplayFast.packedGroup 6 0x18f62a685570c7a25824b2c1711321258618e893892ab17042e3804f0292021c278494b9f123e323b5c03b014a1dac5048a07001300244ae49478076258451b8a35001226824a1c03b006e190c6b1865d154627ac1708970927300ec54089a91ece2792498c0c11301247e50589ed02de2742099c135026627ea48bc7d5147d243602380451385049e51e81ef03ce294c7c98a26824b04944fd8127137d04960928131138d24066ec8900921315ac44a458f8986163c26249018982364c26243fb8c4e22042ca855e878f0fec0fd4331866220241e3848482e72dfc0b98b0e91fb30bc5dd816f17fd0dee1bd8385153523be59e8bbb02ea2ffa46bc3c906051ea62b68ff483e31ea46ba81b683d707c40f58c60825b04b40988900825b30ac0968b6689cb33146348cbb15c6139223acc7f192208b459e412b825611d2439c03b136a27b47b38aaa88eb11d44398129169d233646b88cd19de0e1c66c48e391c6312c1c28c4091c70e241c18c4291af0e241c1838b19bd23361c2838d19b9148e246848b00fd0d1629183449197179c6ee8d38914707dc6b343b783960edc32b436180ea0d82450c2ff1c0d149e139829486d316041b485271f65046e09d811a911f39242eb88d69113385c3168567106d220610a826485b70f5c0fd428185b630c210cc2190502066215bcca7056e2f1243ecdc705ca3b7a15bc2b7190511e623c8c908fa31c2c6e2446388c61f4463281e7191d18063008c3c85b732941928c9c85af0b5c16d4873825611d45b2401183ca00423e8c1ef0fa11f9e01d83410fcd212633384a88adf01f403c856e904707f40d747098e1230da40cc8c9096a236a403cec51cd916fe2df8c388d5b25fc3ac8c8d0d5911e635a8c6708f22b823fec3971c851fb61cb8e848adf15bc1584767808a010c58343958ece0e5430747cd8a9215442d047678afa10643078525100d1d760448f83039600ba3a3c0e11a810ede10b83b68e6b2d04605817517890ce652183391f4d067679185f30339075629281d48e5317cc31b471d825204bc5aa471384660c82306c60d004e3b2a371c04700862cd2300c6e30c022e2a385c54b0aa61682384cc0702de2f0237bcce901e23cb2371c16f17891a960b8816f15f91a5620880d50b2a102a2dfcbc318110e561ca84148b6f16dc2df861a8997181c2fd85d28687132c1a184c7099230da331c38119c518de2ef8f0a8c5f09f416e46238d4a325a310c5d70bb2223a30fc39707220cfa0d4c1a9055518762b3888089970d0c66584cb187118462b388288bd7205441185eb109d0d0e6688ccd099a30ea076c54b049d025604a907d01da36a404a42cd859a0d0a080c6230201129613982ef1d0617cc8084489895212941dd84c4812b02542d584888bdb15c42b386368b4f084c8214489891202547de816d02d63b0c09b88a28a7b1aec32287ba89130254262857d077605b40b584a9026e16ec24486930a7a37f42a580bd063e16542c6824f058a06f22d2c7330c2115e617b897c86870d0c6294539886e10d403f44d580f640921ecc58907b11226190887c88bb00d422bc04307f307ac2d2434399e2133467942cd86860b3462843438992132c6764095812a0d0a1ecc59301ba0e7a110cd331e410256476809507f2249448783c3098230c466081330dee32fc2cf8599193a33140f7838d1b3e12243a586fb0c8a1a5470b851e812b23b41fc80ed129624e4711893110920f6448483af1af21d3c34e816d012a19dc81f887304b21cd4384822087b315b449885e50afa0ec4217837d09f60f6443943f98982115a1ecc6390aee191c3a781b91ada38543a387331ae50f3e3ae862081db0d0c1e788db01da0f3c4898457097a0f644a185e50c721d2c35d83f91136347c42243f991da3b541be88450142376c4618fbb055a14b42f643d988ae12f4711843d07b224bc2f286390e9e1d343a58df70d3a1aec476857d07623b54217809507f200fc294819b12fe40bc77d43f988ba083468f82fd1142169c2b18d2707f1117641b81011039115e61884c919810f6649785e50c721d2c35d8efb1bb605ac08388ed117a0ecc7dd43cf81da0d0c25888d30962247425883cf121903b61a183d901da238a1ecc92507b223521d9c52d07650f6648783cf9b3e1d2c35d86450f763bea1a1c4c119850a265ba8ca7051231aa0fdc58903f507860f781e703c23162181c289043e2062150c03b079e0f1c4b7422f81ae08ba14ccbd71f5e3042130c3d903f7164c2af41dd81ba1f32062c0cb018a2b7a0e2c39d09dd064601d838706f62a82076c1c5129501ae0c887df0322122c0358f5303ba36a4309861701da07ec2bc829883f700ec01b855509b6151483f84d50b3e41347b988ed156e29842cb8a0b20f204c405287fd1a510776035854d0aaa17342e785c70a8a16e424685f10916058c0b281dd12d207ec68c845f0c3a184c13041dd82ca05740b1848b00d63d4c01d85550a8a137426f848d0972258c30b83c3086e1ab403f837103ba130c4ba89b7153a27bc5318a0d025a01241bd81e88323122c0358555091a06444b4845f097636a425b815d0a9a1514309832f04c313bc2d0873704c219520c8c06b007600dc2458f530aaa17342e384db0a8a137427085b90be20a8418b81910c26185c47e84d50b3e41344b188ed0606) (q (ReplayFast.packedGroup 6 0x55c6a6815b084e3d5c00ec5cf1a9a1f9c01d83411482269c50c8967132e0c0c52a4009800205146dd83d2800f001c035886f0001001e00085c10b72001c00487470c35002600080070f5e1812003c007001200040ae803b0682225c83f84db02b236a44768ab7154a25cc83c83c911e100262cd80078a8a020c0008155000e18542e7907b0529001e30a851900023d5c0ae815500760d0444b84db000e002415088f1110e20a4355877d0d3622b44648e9710b9002601d8341112e293c5308a25154a25cc46b89b4800f0564000c5cf00c20194004809d00c2019400480010c26001c00e8f91009e01342e784db20fe0a54708877f0f1a199453b400780ca167c0308007001b36a401d8341112e23ea003c00900ca01842e7809d000e359403281610b3e01940048ec1034e243475d80010c26380c092800d00c227f401d803706823dcc329865f007629bc4b382e113c5001e032859f00c205ac04f800900ca0184000861300760d042aa854507da41fc043809913c627f44d38a55143229dc53781eb000e010204fc4b900ca00042e785b90b9a17047e78f4f000e018483e861300760d047b98009013e117c53484c5064208ec28e409fa0fe384401d8037001a049476081a71c0633ec4fe89a713c619bc326409da0fe0aaa043c09f01f1019600080610c2e3e6a030c03b0682018404380a9010e137426f800100d638f4032800720fe01840af86170c26167c0c88a290076282c5528a610b2e25cc4f68131079207a2043c06500c20004043859f113d021e03084dd09be00040358e3d00ca001c83f803b006e185c3098da911da282c512812d156e02941fc4065800201ac032839d1dfe021c0008065073a01840358da7091e04f404e8a288153057c39d409d80760d0482f80f8810f018400086171e81020e2a685a080c3058c041859f000201ac0308ee71a150186000806102ca184c004803b0682136c10140618002020c0358165073a01840e28403096e12f2041c00900ca0004035803b068215542e68545013a021c041409d8b9e41fc14a85571bd1021e77384c51b5e1472032c06507cd020e255896280cb184c00040618b82171c2478da7027a13c2020c1c11931002630b80018012181400484270b36000401d8341112e36a40048950800f25bc0a485068003001c00080091f3500060b1800100123e6c003c0090b36109a000c0090c0a0024213816520f6166c0048133007625ec0dd80070c8601040008a06808300ec1a080611ed23e540208f6107923264525866f0cc21cc2003c009065e18f44bd896100760d043a48325134a3d8400340618376258401d8f69000e3e52004c061010605b4004808300760d0414f80610aaa15141f88da900c9020e030800902be00247b586150076136c4fe8a7114e6286453b84c91f3901966b288ed123d0186004816312e20bbc38b865c8083288c2668a20801301040b58615001200ec1a084e10b3e0184504899d13b228444fc83850c06049c33784f30dd626f428f4061810e010430a8da90012252c01d834109c2137c2798061055e23b426483c320be26cc4f58aad1f6e03e46108a9a80c3029401d834109b62aac4da89ed149e2adc1c280e9024e41e43f1902880830024020816707c612e42cf85cf0b7217342e08fcf0012185403080a51eaa24c44fc40618aae173c189803b068217042e685c709b6137427085b900c207f44028f93050e3ccc18f80a9150e28b454089e513522acc02380fc80c3252c01d80371bfa28644c3845714ed0106004859f02ca00244a5803b0b9a185403080410786396c0328a0913b228444ae83851fc203944264065878610b44db89ef010625d2020c1650b8217342e785b9097201047e74061814a27e4063895c8083185401d803709ba1384020831905de0a74799831f14362a1c516804707f1010601d803706820c5c1598f6300d20134020804f00a201942d687db1c060dec21c809d00c20fd4694880b0c46287a043c00912960cbc173887302d203746d480a5007600dc1a084dd11da0a8c4a4905f01f204ec0438227015213bc0718185089a260c6b1896513d513be01d80370ce60dec6e88eb285cf0b9c277463d8faa00ea277c97913dd0b9e004859f05cd0cbe4bb803a85cf173400482e702ce0cbc72d842d8c2a25fc261432f8b8217342e784dd09c216e43ef84b91f9e167c159831905de3ccc31e42b38a9a155c2e78315065e021c15982c700fa0c8c277824e865f17042e3842d108e13c2173c165122d00260048f49001236a401d8341112e23b4439400980123de400483d30402059419782b306320bbc18f82e68567155c2e7831705660c52197d07f0c2a25547018961129600ec01b800d121a1b4c1978319050e0fe4511899f01fa276a321cf9912b90cbe10085570b9e0c546d7832e8013245c30a83d312c2252c83f81650ed600244aa89470fbe380c0238943089a190c5a589388c8725843b5894b01f20204321497b814a281c06789f892f300ec5568f67136d0dee1bd803a92e3359432ec9fd13c605bc4e4464392c200ec01b86431ba219745518fe512e125de504899d1ece276248bc03b14e2269c7b389e28fab29344bc89a28377245c3ea81e7142d04ce09981bb141100264b0803b1412281c004899c92df0124021898a92c300ec1c183851545) (ReplayFast.packedGroup 6 0x6c1a444db80361b82251c01b0dad126e00d905288ff006c34c427f803609fa0d5c01b0355119e00d8692882b006c346440b80361a221e2c01b0d0d0e3e00d84a284f3006c13c42f1803619da14ac01b0cd1087600d8666837f006c2d7410d8036140207dc01b0cad03e600d82f0813f006c30c407f80361782033c01b0b55014600d85a2809f006c2ce404d80361642017c01b005d012e00d807e8043102c654401f99a61334667401b803e006c400802100ce203c782804a8037013400d87f9009e1e2c07f87a4809f019c0108f05009e01343fc802101fe012c07c87a6809f019c0108f050036012c07c878e809b006c3c385d90ff2008400f8051013e178c2b880671e0a012c800875e80970084027804b009a03ec0c0859911f213fc5c88b1f02ea2f7204fc7f911b21ffc74b87790ec601960c08db480a3006c3fc82d90f0d007e028850c8037019400d85890041006e00d810d009e012c453801b021a1fe400f87970ee236543a581bf0ead007e00f85e704da3afc3bb401f8f561e943b78497041e1e8c2b281fd0f31006e08687f90036007c10e82950f6e1da43d5849b0ae2027a14ac10d0ff20a541c787970eaa17b43d3438f841204343fc86fd0e961aec0df8d710ead0a5600d801f021a136c10e41bf8d76376c3d8410d862e09d40328e5281f3014402785990a2501962f98064813f136c4074065809e013407c402180ca0e3c010809f071e0434010c4dd037e0144286804b009a0a34010849f1e2213142338481052a1f643b087c8852b25b43f4410d989a130a04fc4b9004101a6135809e80cb105403487f1052a1fe4032810c852b1fe43ed8069082a1fc4028804f009a0a541e284ad1a66184c2f886170a2a11fc21d85d11a1a0b742f385e30f4d0f160258051082a01a42488949169906fe256802080d301a42da87dc80d30a3420a802100ce0144025804d00d21f743ed848f096e06fc1e287bf089e339226ec4b7004110560258051082a1f2a26dc5ef0a2d132e2f980f985de03e207dc0510096013407d44c9858e0c7a24cc4410c4a17c438a448383be2612239cc2d177205bc5fe44658c263a3a22fc5df0a1204b20d4c0250a1215e40d4418983120aaa1fcc051024a0dda1a2c6bd0e9e064a19bc4b1029634f424c87030e4103ce2ef8db10d2e0c5c156862707f20bbc18b8e950c4e0e4c0798e830be60ab42ef827b1b621a842a5821b05be06ac16e8337068a17da046c08d00c5036606c818685730ae42328e6888af3adc3548fec88ab0dfc241442d871204d432743e387c637f2213c13b1fa90f161e28b0a881713346554127824e2472201c88b01fe22da1efc3231fd6093a1cdc06b0c910c9e4a98f330c350ae60c88bf88447159c6db869f04450a560268e20851b2494086c923106a0a344348259041615dc08688d50d9e3a246a7839b0e9e2234171869d04ea0c5c7d282aa851b248c08688d5051a3a5c45c428d924a0a3407f888c851b04347f788d4821b24940868922835b06b401f410d8d9e083c434810d0b65079e36d84b70b1d068e2f88226821b1b3c08687390c6212b40d18db90ea634ec6cf88ff1a36243a086cd031b8e363469d8d9f1172043449041a38f7620d20c4c1630529043667b890f06da23fa07fc5e70bb209a417283270e4e36dc70b862d0a6218d4465874d0ea6043435486b10c963adc14682b91a5e079c0c481a30cb203fa193c2e50bb2378419385311e261b1a16cc4d705b21ce43a58d1487ab0f7c1ea813287f731742fb8e8287f317cc2ef82df09490fc6721871487db168c802802e87cf3b246b443d9862e11c21e3ccff04960aba000c001078d07c600081f087a7000448042db80020b6a1e8c00107f5046e000811a81b7000406d43a180021c4a1cfc0010d290a6e000829a8727000439443818002169a1bdc00120850d0600084ca83f700040fd4339800218da197c0011e590c0e00086f685cf00041ec42e180021a8a119c00104650986000826083bb00040ee42df80023f42164c00108150b0600083928567000428742af800214ca153c0010f0901b6000806c854300041cf429d80021ba2037c00100dd0476000811c851f0004147425580020a9a129c00109f5089600082248493000481f422f800208ba11fc0011da1017e000805e846b0004805422780023cd2110c001206508160008d9a8407000479741fd800235220f5c001049107a600084ec83bf00041d041c580020f42046c001011907060008fb88377000411f41b580020b220d3c00108e506460008ef6830b0004748416b80020b7a0afc0010e5505260008d5a828300046b041338002157a096c0010ba5049e37f88dc824b009c01683bf0b2103f61dd8ef281f309cc16e40f797ca2fa41e48aca81cb2b145cf83c91735038e39b8001046902a60088c66814b000413a8f2d08e1027e2bb88a0813b08142b740999daa0ce2043c04b0eb9020e4248d9c80cb12c411040618b8603da020c2c1028100ee1ea87ec806f03cc3cf40358afe095200ec85504a5004601a83f8801b17a422a4009806a077a003c38100210006003838f0001001e00480011e0e001a004c0070c0a00043a380078012001c0064009800e000400481471b7600040ad81570b9e136c27086171a9a06d400e4009800e003400484270b36001c2e780090002))) (q (ReplayFast.packedGroup 6 0x32cc65c8cb507120f9c64880cf03de02d4142832f044e111c08d8bbb008a04a406881fd0de20d4441180a9195d03462be857b1146370463f8cb109fe1f947a840b5997232cc6ff8361005a0094068857d0af602d47328371167a31fc23a8cb107ee146a068c1fd0de2028c1a88f2508f1027e03e86150e1635a409d8dff013e1894068831d11f903462ae854b046623f203ec61700fa1d1c04a860b0bfe0374312811b0b261624068813301f20c7c5dd80f1065e127465b40f1863e065c07883e317fe05d459e40f980fa1d1c30585ff01ba189408d859301a2081419188fc80fb037403e83611dfa346421c40f1850a03c40b340dd80fa03e407080dd05e6042413fc6250606059a084c4490211034603e86250c16185c1dd83b5077e0f0421c80e106c209fc19780c90942025203ec60b0bfe185c1c8841100fa10c4262407d872e13dc792839700fa10d430a84f701a101f603d807d05f21894305831909ba09ec0c28295058a07ec0cc833c81a318942cf82e709c901462d086f10ada0dda025cf830392034402581cb1d86196c0448119010e014418083ec867b0cf422484708a131c043004501915e1c9448344db8302413a25dc1cb0c5d1296684861a88b3064473a4427821e231a20cc2c7027608821afc20d06be1c3c2d88ebc879f1b2431c43c7879e01921b3ce8d117507060e083c684a70c8c129831e85d312ec1b3421ba0b2086c18a428b896a0232125c13d1cd217cc16f417d82fa0ba4194415f8c4e092c191827b0626152c2a9855d02be1062125c311100e154c2ae8418828309f40a08225042e00ba122c28b005d03b6069889c819317e411340c38afe168448480ec817f032406180bf1f06030c05f80cd047630f20eec4271215030e0618b2f0182167c61340c3819230f47c180c9141e030a064c0c515ae03242cf8c4e81870224125824503b902fe05f8c4f01862cba0d5c45903550a462ef8291025910b635b842c88e30f0401743df8b0e163409940d78c4e38b406b820508c9086e10d802e821b0434083c2f7020e11c2186c5df0b3206f2086c10d0a0214bc7dd8e7e821b09d42ef830d0be20432186c59f04ea0c341778e52861b09d423882ab09b6035c2808137061a14a47dd8e80861b129444a81b1031e0f7c18644db84ea140426d8fbb1ca5140613a85010c2e3532280c39d02861054247425184021afa030c061095507ae10b82b303d6094213ec27d20110fc61f8835681db150c076436d919a016c1b641e383da078c63b400b870e002a1d1c41f003f007c61e437786ee0e8a27dcc3310962efa259c2471f59119605b857d02bd0cfe223833e8823189425941a9805a06a2052c62701490b862e582e084c3162413042c988220b22202c05f1d01027603a809c86ff01fc38f436d86fe14020fcce8f1b1607e41b6846508ee0b3c2c0841d048e074c2fa873d00e63eaa164c0d505910a76304829c855f15b41f4429f84721cda0e0c405055e13ec0e0416d82d20a7c0b64507826e1c5c0d58d64819707bc065836480e301c449444e1838a0ce418f44b388823c5408e847a814f34ec6b580a688af112401743af846e38d2038c92f00e22374449856104d6176c0a58e3e80e3224c03883af117e24bc41e819f0bb6115a1d7c92f107a067c2ed84e3075e14646c186d50e7e22221d7c92f033e189c2ed84b3120a0ebc74b886d04161482259c97f03d2095c10482228027004c7c2407189c601c447b88930bb620f4497819f096634043a0873f0d3a1aa46c48eb710da3a5c45f44d58762094a17fc2ff1a3d124e21984e088d312c4249423f817a1444234823e88df1c5c0b34445813e059a201c14902cd0c0607d861e85271354782420f8982130c2378f108043008461641ab8bf20ce2046c301011a217447b88f30ae6178c47a86350e96191410788c903560a4c44388290e0e23b41a3c31700cd0a4e47a8d17105106ae2b985e311ea18d43a58645095a1c1c414408d91ea06ac44385d9060223cc04688eb0bd223dc2b886111c9106ae7f788c911ea083c47b408d868e100c03288ed011a232414988f6811b23d414685f10c4e071421d8445088623dc2bf830111e6178c78f85d71a6623c4474856b011a06aa201c8f50bbe068c47b8275041e23221a3c8f7110e0d1c45680ff11e90d1e18088f31b1a1d2c35d8e97119209ac7848828860323dc41488f5051a0c046b7885d0a1a3fa427b88f10ac238540dc834711d61ae44748d4f0c56221c02f8064868f1794323430191ea14344568fe909ee23c42eb88290bce39e46db420f86021d2c6c688f30806083c47843018d761914180420f868e158410788ad1ade2172201c4030e96363447985ef0bba005a201c6bb0c8a23d4180c7bb10510a4e180806580ca234c283891c80cb20cc48d829310ce0a34032891c852724742018293116e085414681810e4a36c444544039d2e246c18b84031239141e48d84d70e7234543a586bb0f7620ca062c0c5184e031c56b450187120e3467344fb8aa6152c06b815e89e301ac160c13d0581117e0a48ff08037006c22f41a9803606a2079c01b01e50fb600d83ec824b006c09243b780360eda277c01b0a45020e00d808289db006c80b44e1803615e204ac01b0129137e00d853885c3006c17042638036098a1d9c01b0765137600d86dc8693) (q (ReplayFast.packedGroup 6 0x1d14325872c806f15b4086862707260bbc74a846d082a0bc401b844b07d10296258806481470a7c06a823903ea073c7d64039843e00e204ec15302b23a1a049cd211d1102266d987068103043c40182bc80271b7c19482110306004a033cd850c8a11a202ec31b0c4e0a3c6de40518002186a021c5dd0a5206f2020c5d91fad00d61348fa8805700ac011811505ad00ce019808f012236848238ea4806702c427c8da10aba411a018c427126d006e73a82df0056156473740038002130c26086b9006a0fd417785ff0c16185c30a835b00062044206801b08f6172425c839f12fd006e08e87171b7a29fc53d8a01151226ac5418029009200cc193842b03ca28ba001c4c3006a000c08e8559041d000e17b80bd1b7625fc25c40018006000431285ff003600c424e8291060612dc0b382e70006189400d8031093a0c0c2ff8001096e0a440b38dfd0c2a01043128291038a0bbc028857f00861682028c31d185e2ffc0b88b3c808718942708f368083162c2ca80da807b0c7c1248322806b10c42494031800200c418b847e8063000430585ff05de189413c82270236000c18f8600803700041a3800105de0c7c30b800100060bd417b862502da0a341a184df05cd004631284570035000e000800305ee18546dd87470f99000e31280010bfe1854001802d004a006c0088031068e00b417b818700ee009401480d90e8e00d41a782ef05c60234146803d096a206441d8dfb117900d61f583c50e5d00c6001801100020bbc1a3831e8023182c2ff800105ee00b4312802500360bbc110849d10220574778831f0e69000e00082ef000620440ae815700620c7c0084031814a06fc23f40118c4a000417b82ef0c16088447740038952000417b8747102236ec06c86150892111c017870b01250006000860b0022022400185ff00620c1411384c48063000430586250022047404480030c2e185410e804320b20614197849f06c20c246a081fb017a16fc3848ec3016e092401a84f303ee06547e980410472205c27e812100620234210828c806300c43e787d70fa603fc3c040318b061c241c4803100a22ed404f88a880a3305c61f4031871210ac7a88c3e8003182c3128011023a022417d8003092217fc30b861507ea0eec22f80310692010c82c8185065e396c0ae816509e637fc184828305c202f409585bf102e00fc1ab80010b2a10341b687090b060cfc286802f103e02043e280510c82373c215867d01ee0394075815080a307845da8c148063182c2ff862500060224008845f0c2e04741748615060a0c1c02a832f00020f4c223849d0b2a15ac79283550062071c4088eec80630fd4206803105620b147e9814506620232018c8cd0da201dc03d8dff030e0b140958783090a040c198876d03c2373a008c60b0c4a028c20c80570022014404480030db6003c6fe808300620c1419780a90942185440985ff08be185c0958227024a0c1c17d8491065a38540fd857d208e04cc04e833b0e6636bc2b5807706f237fc43a80c51e4a3a5c0f780b10102019c10f8bad016a2fca008c6250112000c0518305065e182c20c8051001e02a425086db1bfa020c30a88130bfe117c11383070c2e239443a832d00ae38541fc81fb018e07bc018812b05f61244008809f1a5224cc2718f25066a0664026808100ce02d44ac405181121b6c001860b0bfe18940518305044e0cbc09283070c2e18540a2815d071e129c7de805d0a92154474b82c520ea066471a8f251a560fc43fe80508153129c7de83c1017202cc74b836081471374044c3190005020e56b8ac902de2b3a033c0c71bc901763738fd30331010e03f905901060c541df83c1050600ba001c0430b2a162c00186250c16185c758806700b901f613d830e80cf3ac431282bf036a032404a84a1093a04cc14a83a08087000c179807d0c4a182c30a870b1a8a010c16281b5064215fc1bd824f1bfa204408440438c1618942ff80431022017647e811d196d010e1798625047e23bc15382c30345000e03e860b0c2e185402e806701121f3438582fb1bfe0d84312837f08fe3bc4188811d1a823fac001401187160e3433140038e1612440fe86f1014605846fe8679104602040958103119a010c06580d11012004436180030ecd0046095801117562ea45c780a916a1034657a8b7b08ba2e0a065c12b008a02d40658bdb00222f92065c045180200445ad80450022032c5f840b5808a1b4407581510cfe194c0b78c16808723e40218b8d17a62d645e58bd5015303a44204043808605bc58e404382ea300a001c0450086000c5798b0510822c0204fc1ef1ea1019e1b0858b04020f4423f849f00cd022602e83611a8211fc0df827e80bb0d8403e86250bfe182c30b8615013e02240a4819100ba3504201405d86c2189402e858b0b2a07f4150405d8892008c0148dff06c21f3402e84a901520c746598cb9196a2eec5b98389019e07bc38e8045006634a42718f3d0d6a12dc1ab40a986f6028a044c09f06c202a41bd8089004a028c18f80890152027c068857f00fa1bc40e6824d1e4a07dc0ca80b481a337fc1b084ed088902d60cc81f71fa638ec0a281668113027c054837b0afe37fc31285ff0c2a0a1419783f1088e0cf427b802f02663cf42ca831f1b8a022423c40a9813e37fc03e86250bfe182c30b8615063a) (ReplayFast.packedGroup 6 0x1b2c028406780ce019202dc8e30cd5014e03e852b011e07ea019c0070e69007625a828c800f180400380d31dca061c6a0807b003a166c30385fb0a5214942c3858d00a617242e8846503d63c8c27c803308ee102434840338ba21724069833b0066104c07e832707721942029c0d301223abc542846503d613e402d805312760abc0ad86ac80b71ccc20987591f9100760698187027e01ec1528d41000e3b945ba801d01a635047728f01012216dc029856d1276036c12a85a080a712e44768cd4803b3c047578091199e2f1466985bd1e4616dc02d80530afe327c664806d19aa00741ed84b8803b15fc0eb84f9011e00742ca8132800f034c7728e2d030e350403d85990b26162478085b701ae04cc757822f048618341fa82b7190633240038cd680b7034c2328ea50a9215ac2b6805b208d024682080ec80eb04f42ef807505720b4c16f40878b26035a03fc00f0c020c8418f8247099501f604883fd0a5501e644d893f1d1a211203ac5df03560ae2039c4b911da2382036c0e7089e131c22a406386ce2082030c625096e079c03f81e8808f102c023405d841a158c8014057864608f41d7405386663f1c252404d91360b94461404b976e2cec0ba8bfa809312bc1af40479d2e03ca022c2ef061900e603a81a8805f0c5c083402b877e0cfa002c0050dc500a625880ce804f0aec176872c804b1794460402382860b42006c131026a3142002c00d000a015c01282cb00461c6c1238a84804b0034002829f00ae009438d8ea5059e242a012c00d000a0a7c02b824709d6242a011c1f7059601ba006c005001a3a940238c1d000a003439b80b918ee008c0238057190606cc030400d808e320c0238057047631dc01c8c1d00ba011c01c8c1d047600a463b4005808e009c002800d190608ec63b80250053011c02b8325099231ea012c047000a00e460e400d808e001464180270641001602b8005048e0092002c027009a015c01482cb000a04dc0158527001a0744025802e801b015c09b800d0ff61e5402987b8801b0114023804900c623643d987b50ae210f4006406398160a240a58788805f015c002813700520b2c0158527004e00bc7c1831902cd00be02b8029059600ba029c14b0ee900ae02b800500520b54165818d03e600ac02980ad03a23cc42ef890b00ae012409c82a70a8e2a7c6a385a480a7015c014800500560b2c485804b81a61e4c78d402b83e6035411c8264800b015c0318401081e00a416582d50056044c02580a3039e0ad403683ed015e17dc00280531942329c5738c6b043e32dc0d0886102aa0a22036c05700520b2c0518ef51215018e0248cc880530124664805700c63c5c753811f00521f0c485406388121004726806300521f0c79980391215018e20484011c9a015c7308363022e01e40ec802f8472242a013c057004e3a5c057821500c6091c82c8315050603d4017836b0a15018e01382150b0a02bc74b8057008e0124643840100c6416418a828307da03d2031c027008e08ec63b8039183a015c023805d80ba01861928c7a807313ac02b402780ae009c01284eb0071009616780610162009401183bd03b607e408f4061859e01d403981d300521f8201cc057004e3e0c03083070c4e011c0248c8715b2103c20081bb00c601d403980d5015631dc036804717ea0124643830500ae001463d807d005203bc5b680870072315a043c3d9035d01f63138d5902320fb423581a70432071427a81b680c7011c60e80570162008c0d98c7b0b2a040a013c057008e009c03e8c82804f034c05880270046018c10d407d80fa015c73881dc80fb03547fe406384f63982030c04900c2100465e406180ae13ac02380611d8a091c640406180ae3e0c030807d02be0b1c06a828080c311bc02b404d809a0eec4b4404d80ae03fc084805700c20b541658625024a41042dd8449054e0b7c043804d1d92242a026c3bb0396018c026406182120eec030410980ae346402380ff059e320402380571a3203fc1678049190e1004644840f05a60eec31284ab0b76111c153845905be3074645807b099a0ac436d84a720e605946428ad907921f02081c32518ed03fe29d904081f3187431940e38592038a07bcac315d62ba40c58ac881e302bc12240eb88b6105a074c3691d1e123a072c55d2035036e3bd83f2806b084c10b801080270b94009803481b3019c24b874b1c1d033e033896a81971ef43528172818f031c0c0828c818f032c0638328819720f436386c50c8a340c68a40c7907a031c06c88371c2e1d0439c87451bee340c340864b0df234ec6cf832b01961bf474480cf026a036c24386fb0de61a3c33a825f018205dc338817881b70e341c2834c819f385c3a1847d01a2134c067825f0d4e1b04214879107060d3206cc0d9018e037424080da81bb177406e40db81b6031c14680d11cb6023206dc0d9107a031c21d8441051a20c42f28d9f079e1d343a586ef0c8a385c41b80e50902034422880db011903962dd80dd8a52014206dc25710620d64294850d12fe20e41ae882a81b3170c41e80c701b217c42f98821091212b40e1882481b3036418b883d0be6208407f881a81b3171472840d18aca12d44af40cb907e346441640c7851a019477d80670e961c3c41e40c58e8a1d4c68a40b58e0a1d1423440b3996e081c1d140a98462)))) (q (q (ReplayFast.packedGroup 6 0x146414680650962008c6f9819b1c9e1ce42a0892f051a0194258812680470024294892880270024032852900e100260328529004607fc009828d0052002430a8025005a09cc41d88db07ca22f2016c53f03120eca011c013051a00a4004861504ee008c29f818907660092011c18f001209dc0168013051a00a430a852d0a5e14a42cc858d00460d042ac8353004a256c82683e902c20aa2012c28d011a20ec02488da8047004c29285290b920f7c1d2801991b624ac41d805d124d004e00486150a5e14a413a83171b7e0aaa004c28d0bf6185429285290a32008c01480250bc636343a787511bee1c6434285031122002400980191b1a1d3c6fb8e8d10ee060404940138052004c40a80199d2e1eb40314013837208ac2f5827b05ba042c0c08179045a0f3a004cd8d0e9e1c6428185050ea6192c3a586bb1bee1d342f1857100263a340048019104d004e4738059106d002635485db1d1a209c3b2826b0eb60404366814f029a10fc27480130011009601488a5004a00a4427894d0d361aac37a887a804b036446c884f0efa2532011c02500462502012c61d004a226449e8879108500962f185711c920444203402380f23c3c38840218ab6085c0c780fb0535006e2f38024801b188407c4005800a0c5c2058036800b001413985df096e0324262838f07020c8400d87231f7d001602584c3051a001404b80451e0e008a002c3210afe130c17785f304e615b41468393000a12ec16e807f0482091c0e4809d02660edc027886f020a11b4021807a800b0e4c190857f05de15b403a82cf1f7601142cd82b300ae001404e84f902ba03940514005800a09cc1438021001a0b3406681e302c606241b784950302016a02bcfbb0b360bbc1398d4d055a0ecc0ab82808097130c542804b150a355c1468057196e14442788cff003d015e54285df0be6355c0c882ef02723c6c65b839b02ba0eca025c3931aae317417785f30ada177c2bf827d028208942218243054e1442015c0c70ace0a34015808d096a340439c87431a0634d423e804b00ae34c468f88ce80af176402b404b818e00ac046828d096a34043a2864b0e72340c3a08df70afe159c2ec804b1abe363469d818109a205f4195841f084a108c12b86f11d2e1e6c3ce809f00c5012e063802b011a0a3425a8d010e8a192c3a1847d030234bc6988e97116500ae06385670bb2345c39c8d030056012c02bc2d91abe363446c8d6f1a7622aa025c0c70056345c39c8d35007b347c46e402b818e345c39c8d03051a018474b802b00ca12c405488be8057060469d80290a01003e007815d0531008e0c08a0e803b18942bf8339088e00d4312856b093604ca00dc0470642317200bc565003a188473d40158f421802008c02b0022005c0194011805634dc7738609027a1f1c1258011002a153a00bc02b000e34dc773857d0c1217f430b801b073206947fb8e851fd2164c00b8253083a12cc02b81c0803700ac003886f0036164c039800f0c4a070200dc02b0036001c046886f1a6e3b9c2be86130c2e183c3fa898d1bfa41b401183cb10a2048c25c8583131a049443a84731026020c1b984fd007a0c94622403d87920e1c4068853013d00ae00d800710de34dc773857d0c1217f430b84c11bb20eec160804b09ee00f4015808b00460a742868f1109c20d6c25988c4811702340458dfd06620594065408b82ce01ec1828169093a04b203dc321063e0c6425d81b10a4d00ae2fe886f000e006c2608dd9058215f41dd804b007a34dc1ce81fb0b260ffc247802b02860a840b38307063200d4190404b9dce17f41cc86d91fee0fc401f86f105ce0a5c0b3403d8f42023405e8dfd00961c2401e84fb07922b1a01ec16f0ee5006e4378d371dce165400d84c11bb202ac1e983bb058222041d080bc8037167c4378ee7002200cc6d7800e802315f430986090bfa04f4074801a800f34dc773898500221d6470f87c71b5e001a008c9850982004401e40578b960b72025cc3315a60f2461b403d876210bc2b6857d0c4a12dc3d4825506fa0f84751401187622614217856d1dce15f427b803f069617f401d84c11bb20f4c25b87a903e2022c0c780108077387c0ef8daf150900c60238e80805f037c017400b81c2002a017c0b7010a061c09c807b1a820a940bd8257207a22042bf859b07a216f4715819d005e00cc14c8057046e0a8c1ba84e7126600c4052828c805f0574189400b8b3e021414983c3030e08a403d8627045e04fc09c802f02423504152803d053216642c48efb012a026401d803f08c62b8c019804b060e09744ab83d501ee087c0058c6c807706dc0f8803b09ed0256313816b0096085412c894e807b061c09c802f1a82189c0ae815b07ba0f5c16d8ef1006613dc102830b10b600f42f982dd03aa1392042c28d09820212043c56d0c4e387c0ef84d51f061ab2042c0b7030231446188085059a021c0078137012a2512042c4b9078602fc0b1816517da2da456b812f010a026c32f866d1d9902563138095059a05a41838260816f02c431382c10982120c05b81471e0e36ec7ed8394816f130403940b18c4e0b0425f8d3710de01cc007893b049202da057c0c7104d02ae2ca80e2814715b41f7409187be186a047c6130fa101f62b682b901c600f405e406d8aba152c80783cc80a3143429285ef06b2) (q (ReplayFast.packedGroup 5 0x2c46d80110032005400e8d6f003618e43a586bb004d00760088019126a18e43a586bb003a002c009401d800e019200cc0070022003c1464015800e005425e800b00120c845428cd70032167c0298437086a32842888b41030e3b940f782a508c2030409f8cd3178a2dd41c683648033002c1908007002a12f400c85090a2100660038015001612f41908ccf051a21bc66984c7016500560038009051a10bc4bf84c1012e077a005c00700161304043400b8ada001c00484bd002a15fc042802f0016168200ac00700220a34007883b10d6029c481400f80520192003c00f011a079c007808d076a12dc3128007085e07a476a80a10952119c2e180dd00d9003e007801900220a3425a8e9b0e72340c26b8e9f11a1003e00c83c30002003c2f980471d2e09ec00a828d096a00dc00840158c4a008a007c28d003212d41e18031002a085400e856b09ee1774712820507a6080c08f8e8508fe003c03b8e2a803b0a3425a8011001a1ce4681802c802b0a340088031003212d41e18037064615ac27b8529007e177471284dd20b23fa40d7811f098a08d415280148033244c0128031004a177c1438011051a17941e180010c4a00d415a8393107610ec00e87ef11b61fac74f874d0e961d4c37786bb0c9601442298f09003209c413783ad075218fc3598181099e0ca412d82ea806b004474f874b0d76236c013c8bd1bb620ea012c011004a3a7c3a586bb11b6224468f883a804b0044146883b11220604049872510d63a5c45e40238e2a007629484f7088e3b747804011907a24bc2b38011122a009400e886d1d2e237401180411125008e012892f051a017c03280a501750076497828d04b2082c00e889300be0294386401d925e1764111819b033e00fc4944011889a1fdc3f980250be60ad4497828d0302009c44980c70ace004431280310672237421d84470a7a1b1c3768da506520cac011886d03da15fc6b7801d006a24b449481fd0bd2175c14584531cae134421682ea80230094497828d001201947dd8337002202c446e4027925e17641468181004a031c68b904f0e7221b469a8e97007900961468043117e2454012802711250096146892f004a019419b8e8111b900961468043122a22fc0c0892f0062237413680c70a7a3ce401286830d5e0204145846710d9010e497828d0086029402288bf082a02a44494045925e0a340218065016a36e445f88dd1bb620f2021cd19051a06042208045096e010a022cd25008724bc146808d1222241201bc00d0e72340c7448d9f10c900b637e8d9f116900960448f08804705fc12e832a8027236c345883a801318540098009125e) (ReplayFast.packedGroup 4 0xa3402f82ef00120e6c0528013000a12e42618cc280270bbc2ef839b08da09cc1558d4d037a1ae400a40038032177c00380130d72000c02f82ef04e600240de839b1a9a0aac236801580360054245848d0be2098c010801f09de10cc056801d011d007e246848b04c606b401c81f31fee03c4810401d88662464061401b8bbe0bbc0de848b091a0e6c35c897f04c6005619083fa8007001c00c8013002a000c246903b001225fc245826300d60ec42ef8dbb003606b4128867b0b9601f200dc42f076215f432a80eb0075000e003903b001225fc21785df051a192402a8eb1003e000c1a14015800e004c68c808d0d72004441d80150756236c2b4892a802b237c4618e1d1281004e0038015120600442ba801100ca18ec3a586bb0025006600c800b003622142ec8007051a3464015885909b602ba005c00b00c9006e00c828d0022001c06284d71b721ce40c9841b0e96023477e80668033006400888db0016135c362801b00460a3400880070302346400e402391060f9440e401d90fa22c42ba82ff1041006e146804d1c19006646d800b0022006444d806910e235bc4a08059108900660038d19000e005646d8efd1206023400883450a6e15d4809883a80170a3400880290c520042003c0191226002c046800700220f1c146400b8032))) (q (q (ReplayFast.packedGroup 3 0x1c000840503021c944484001800e000468c800a8003000c00c85df000e17c4008800100260e6c062858d0b0e002429485251b72189422082270946187409982670412001417e85e30ae2223a009c0010032177c00385f10022005428c80090c2614a429785250c4a110425180910412001426c85070551001600385f10032177c11382670022000c46c904b01890006002831f0032000417a84c3150a01bc0094015800a0c7c00180190bbe001c2f8861b08da12045fc80150ba2004c25184a9051a12dc04688fd02f60342009c005063e004a00ac005063e00642ef80070346004e2618032800b000c00c85df000e) (ReplayFast.packedGroup 2 0x20bc0498862800b0a340088001000e000c22081850baa09ec24c84051d2e3bf40468d19096a003406380170a6a1d0439c85a9074e340c744885e8007001c77e808d00220a3400180050dfa1d2c322841a800b000c00380011dfa023468c840510420a3425a81810e1a244442b802b10fd000e45e828d0022)) (q (ReplayFast.packedGroup 1 0x16002828d0302004439288bc800b22440008415000d000e00380011dfa023468c8011051a000c74b8005203a365c0c0874f0dca0024735886a8013) (ReplayFast.packedGroup 0 0x14680110006003c002800110d60a340c0883b01260042000ce970001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22322 : (runProg 6 (evenMask 217) (s22322,get4 s22322 0) p22322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h47 h64 h77 h78 h86 h96 h106 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s22322 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4668 u112 112) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R Z6316 u31 31),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,(R (R Z7354 u30 30) u77 77),Z2010,Z2010⟩,(R u124 Z3086 124)⟩,⟨⟨Z175,(R (R Z5317 u42 42) u106 106),Z175,Z175⟩,⟨(R u121 Z1279 121),(R Z6582 u31 31),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z7594 u30 30) u47 47),Z2242,Z2242⟩,Z3460⟩,⟨⟨(R Z464 u42 42),(R (R Z5712 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6909,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2634,Z3735⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6042,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1828 4),(R (R Z7179 u31 31) u77 77),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2844 117),Z4271⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5092 u42 42) u86 86) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1097 u30 30),Z6378,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2032,(R Z7424 u30 30),Z2032,Z2032⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z269 78),(R Z5406 u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1328,Z6646,Z1328,Z1328⟩,⟨Z2326,(R (R Z7657 u31 31) u47 47),Z2326,Z2326⟩,Z3536⟩,⟨⟨Z546,(R (R (R Z5769 u42 42) u106 106) u112 112),Z546,Z546⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6934,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u120 Z2693 120),Z3799⟩,⟨⟨Z885,Z6118,Z885,Z885⟩,⟨(R u68 Z1864 68),Z7197,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2908 120),(R (R Z4330 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5159 u86 86),Z88,Z88⟩,⟨Z1166,(R Z6454 u30 30),Z1166,Z1166⟩,⟨(R u121 Z2121 121),Z7462,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3323⟩,⟨⟨(R u4 Z340 4),(R Z5479 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1369,Z6742,Z1369,Z1369⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z7760 u30 30) u47 47),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3596⟩,⟨⟨(R u68 Z586 68),(R Z5830 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1712,(R (R Z7006 u31 31) u47 47),Z1712,Z1712⟩,(R u53 Z2736 53),Z3877⟩,⟨⟨Z940,Z6178,Z940,Z940⟩,⟨(R u117 Z1917 117),(R Z7259 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2936 121),(R Z4487 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5263,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u120 Z1215 120),Z6518,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2223,(R Z7512 u30 30),Z2223,Z2223⟩,Z3376⟩,⟨⟨(R u68 Z378 68),(R Z5566 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1393,(R (R Z6839 u30 30) u31 31),Z1393,Z1393⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7812 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R u78 Z696 78),Z5978,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1788,(R Z7073 u31 31),Z1788,Z1788⟩,(R u53 Z2758 53),(R Z4167 u86 86)⟩,⟨⟨(R u4 Z976 4),(R Z6250 u77 77),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R (R Z7297 u30 30) u77 77),Z1963,Z1963⟩,(R u121 Z2981 121),(R (R Z4566 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4691 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z6330,Z1023,Z1023⟩,⟨Z2016,(R (R Z7365 u31 31) u77 77),Z2016,Z2016⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u65 Z202 65),(R (R Z5363 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R Z6596 u31 31),Z1302,Z1302⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z7620 u47 47),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3493⟩,⟨⟨(R Z490 u106 106),(R (R Z5736 u112 112) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1478,Z6913,Z1478,Z1478⟩,Z2648,Z3758⟩,⟨⟨(R u1 Z814 1),Z6070,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z7184 u77 77),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 (R u120 Z2893 120) 128),Z4283⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5128 u42 42) u86 86) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z6402,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2053 u56 56),(R Z7435 u31 31),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3175⟩,⟨⟨Z304,(R (R Z5417 u126 126) u127 127),Z304,Z304⟩,⟨Z1335,Z6666,Z1335,Z1335⟩,⟨(R Z2346 u77 77),(R Z7720 u47 47),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3566⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z6939,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,(R u124 (R u120 Z2703 120) 124),Z3806⟩,⟨⟨Z892,(R Z6134 u31 31),Z892,Z892⟩,⟨(R u53 Z1877 53),Z7209,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u57 Z2920 57),(R Z4362 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5176 u86 86) u112 112) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1174,Z6466,Z1174,Z1174⟩,⟨(R u121 Z2128 121),(R Z7471 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨(R u4 Z347 4),(R (R Z5522 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1374,(R Z6761 u47 47),Z1374,Z1374⟩,⟨Z2467,(R (R Z7779 u31 31) u47 47),Z2467,Z2467⟩,Z3619⟩,⟨⟨(R u68 Z592 68),(R (R Z5846 u112 112) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1736 u42 42),(R Z7024 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u117 Z2740 117),Z3881⟩,⟨⟨Z948,(R Z6194 u30 30),Z948,Z948⟩,⟨Z1937,(R Z7269 u47 47),Z1937,Z1937⟩,(R u121 Z2940 121),(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5270 u42 42) u106 106) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),(R (R Z6534 u30 30) u31 31),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R (R Z7528 u30 30) u47 47),Z2228,Z2228⟩,Z3412⟩,⟨⟨(R u1 Z392 1),(R (R Z5653 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1406 32),(R Z6860 u47 47),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2582,(R Z7824 u47 47),Z2582,Z2582⟩,Z3691⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R Z5994 u31 31),(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨Z1797,(R Z7079 u47 47),Z1797,Z1797⟩,(R u53 Z2763 53),(R (R Z4184 u86 86) u126 126)⟩,⟨⟨(R u4 Z984 4),(R Z6270 u77 77),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,(R Z7301 u77 77),Z1971,Z1971⟩,(R u57 Z3013 57),(R (R Z4572 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4707 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1041 53),Z6342,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2023,(R (R Z7392 u47 47) u77 77),Z2023,Z2023⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5380 u42 42) u106 106) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1315,Z6614,Z1315,Z1315⟩,⟨Z2295,(R (R Z7643 u30 30) u31 31),Z2295,Z2295⟩,Z3500⟩,⟨⟨Z517,(R (R Z5755 u42 42) u106 106),Z517,Z517⟩,⟨(R Z1497 u77 77),(R (R Z6923 u31 31) u77 77),(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2661,Z3775⟩,⟨⟨(R u65 Z845 65),Z6082,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z7189,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2898 120),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1153 u31 31),Z6418,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u120 Z2062 120),(R (R Z7450 u30 30) u47 47),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z328 u79 79),(R Z5462 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1339,Z6682,Z1339,Z1339⟩,⟨Z2351,(R (R Z7734 u30 30) u31 31),Z2351,Z2351⟩,Z3575⟩,⟨⟨(R u4 Z563 4),(R (R Z5800 u112 112) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),Z6944,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2721 53),Z3854⟩,⟨⟨(R Z913 u86 86),Z6146,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1900 117),(R Z7224 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2928 57),(R (R Z4384 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5186 u86 86) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,(R Z6482 u47 47),Z1179,Z1179⟩,⟨(R Z2210 u47 47),(R Z7480 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3352⟩,⟨⟨(R u68 Z361 68),(R (R Z5542 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1385,Z6781,Z1385,Z1385⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7787 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3635⟩,⟨⟨(R Z624 u14 14),(R (R Z5862 u126 126) u127 127),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1761,Z7039,Z1761,Z1761⟩,(R u117 Z2744 117),Z3885⟩,⟨⟨Z961,Z6218,Z961,Z961⟩,⟨Z1945,(R Z7280 u47 47),Z1945,Z1945⟩,(R u121 Z2944 121),Z4536⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5290 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1254 57),(R Z6550 u30 30),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2234,(R Z7564 u47 47),Z2234,Z2234⟩,Z3418⟩,⟨⟨(R u65 Z421 65),(R (R Z5666 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1429 124),(R Z6881 u47 47),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2601,(R Z7837 u47 47),Z2601,Z2601⟩,Z3721⟩,⟨⟨(R u15 Z707 15),Z6010,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1814,Z7124,Z1814,Z1814⟩,(R u53 Z2817 53),Z4200⟩,⟨⟨(R u4 Z990 4),(R (R Z6284 u47 47) u77 77),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,(R Z7308 u77 77),Z1975,Z1975⟩,(R u124 (R u121 Z3028 121) 124),(R (R (R Z4584 u42 42) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5076 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R Z6362 u30 30),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2027,(R Z7402 u31 31),Z2027,Z2027⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z249 u14 14),Z5392,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1320,Z6630,Z1320,Z1320⟩,⟨Z2320,(R Z7647 u30 30),Z2320,Z2320⟩,Z3527⟩,⟨⟨(R Z541 u79 79),(R (R Z5763 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z6928 u77 77),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,Z2666,Z3789⟩,⟨⟨Z859,Z6102,Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z7193 u31 31),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u128 (R u120 Z2902 120) 128),Z4324⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1161,Z6434,Z1161,Z1161⟩,⟨(R Z2078 u112 112),(R Z7456 u31 31),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5466 u42 42) u106 106) u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1363 u31 31),(R Z6704 u47 47),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R Z7739 u30 30) u31 31),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3589⟩,⟨⟨(R u68 Z577 68),(R (R Z5821 u112 112) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1698 65),Z6976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2728 53),Z3873⟩,⟨⟨Z917,(R Z6160 u47 47),Z917,Z917⟩,⟨(R u117 Z1909 117),(R Z7245 u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2932 121),(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5225 u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1184 32),Z6502,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2219,Z7499,Z2219,Z2219⟩,Z3359⟩,⟨⟨(R u68 Z371 68),(R (R Z5546 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1389,(R Z6815 u47 47),Z1389,Z1389⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7803,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3644⟩,⟨⟨(R u78 Z692 78),Z5962,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1765,Z7051,Z1765,Z1765⟩,(R u117 Z2749 117),(R Z4143 u86 86)⟩,⟨⟨Z968,(R Z6234 u77 77),Z968,Z968⟩,⟨Z1954,(R Z7290 u47 47),Z1954,Z1954⟩,(R u57 Z2953 57),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5302 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R Z6570 u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,Z7576,Z2238,Z2238⟩,Z3427⟩,⟨⟨(R Z436 u77 77),(R Z5686 u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1441 u96 96),Z6904,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2608,Z3729⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z6022,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1818,(R Z7164 u47 47),Z1818,Z1818⟩,(R u53 Z2822 53),Z4236⟩,⟨⟨(R u68 Z1006 68),Z6302,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2001 u47 47),(R (R Z7334 u31 31) u77 77),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z3041 121),(R (R (R Z4588 u42 42) u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4670 u112 112) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),Z6318,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,(R (R Z7360 u30 30) u77 77),Z2012,Z2012⟩,(R u124 Z3087 124)⟩,⟨⟨(R u1 Z176 1),(R Z5325 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z6584 u31 31),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u42 42),(R (R Z7602 u31 31) u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3462⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z5715 u42 42) u106 106) u126 126),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1472 u30 30),Z6910,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2635,Z3739⟩,⟨⟨(R u32 Z777 32),Z6050,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1831 4),(R Z7180 u77 77),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2845 117),Z4272⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5100 u86 86) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),Z6382,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2041,(R Z7425 u31 31),Z2041,Z2041⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z277 u86 86),(R Z5407 u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1329,Z6654,Z1329,Z1329⟩,⟨Z2342,(R Z7675 u47 47),Z2342,Z2342⟩,Z3540⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z5772 u42 42) u106 106) u112 112) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6936 u30 30),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u124 Z2694 124),Z3800⟩,⟨⟨Z887,Z6122,Z887,Z887⟩,⟨Z1865,Z7198,Z1865,Z1865⟩,(R u57 Z2914 57),Z4340⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5167 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1167,(R Z6456 u30 30),Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z7463,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3325⟩,⟨⟨(R u4 Z341 4),(R Z5486 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1370,(R Z6745 u47 47),Z1370,Z1370⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R Z7763 u30 30) u47 47),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3613⟩,⟨⟨(R u68 Z587 68),(R (R Z5837 u126 126) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1724,Z7010,Z1724,Z1724⟩,(R u117 Z2737 117),Z3878⟩,⟨⟨Z941,Z6182,Z941,Z941⟩,⟨Z1924,(R Z7260 u31 31),Z1924,Z1924⟩,(R u121 Z2937 121),Z4491⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5266 u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u120 Z1218 120),(R Z6522 u47 47),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2224,Z7518,Z2224,Z2224⟩,Z3380⟩,⟨⟨(R u68 Z379 68),(R (R Z5570 u112 112) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,(R (R Z6845 u30 30) u47 47),Z1394,Z1394⟩,⟨Z2560,Z7818,Z2560,Z2560⟩,Z3682⟩,⟨⟨(R u78 Z697 78),Z5982,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1789,Z7076,Z1789,Z1789⟩,(R u53 Z2760 53),(R Z4172 u86 86)⟩,⟨⟨(R u4 Z978 4),(R (R Z6254 u30 30) u77 77),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R (R Z7298 u31 31) u77 77),Z1965,Z1965⟩,(R u57 Z3010 57),(R (R Z4567 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4692 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),Z6334,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2018,(R (R (R Z7367 u31 31) u47 47) u77 77),Z2018,Z2018⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u65 Z207 65),(R (R Z5374 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1310 u30 30),Z6602,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2276 124),(R Z7624 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3495⟩,⟨⟨Z493,(R (R Z5737 u112 112) u127 127),Z493,Z493⟩,⟨Z1484,(R Z6914 u47 47),Z1484,Z1484⟩,Z2649,Z3759⟩,⟨⟨(R u1 Z823 1),Z6074,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1837 4),(R (R Z7185 u47 47) u77 77),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u128 (R u120 Z2894 120) 128),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5138 u42 42) u86 86) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z6406,Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z7440,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3179 u64 64)⟩,⟨⟨Z311,Z5420,Z311,Z311⟩,⟨Z1336,Z6674,Z1336,Z1336⟩,⟨(R Z2347 u77 77),(R Z7724 u47 47),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3568⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5781 u42 42) u106 106) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6940,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,(R u124 Z2706 124),Z3823⟩,⟨⟨Z899,(R Z6136 u31 31),Z899,Z899⟩,⟨(R u53 Z1879 53),Z7210,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2921 57),(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5177 u86 86) u112 112) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1175,Z6470,Z1175,Z1175⟩,⟨(R Z2131 u106 106),Z7474,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3339⟩,⟨⟨(R u4 Z351 4),(R (R Z5532 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1375,(R Z6764 u77 77),Z1375,Z1375⟩,⟨Z2469,(R Z7782 u31 31),Z2469,Z2469⟩,Z3620⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1744,(R Z7028 u47 47),Z1744,Z1744⟩,(R u117 Z2741 117),Z3882⟩,⟨⟨Z954,Z6202,Z954,Z954⟩,⟨Z1939,Z7270,Z1939,Z1939⟩,(R u121 Z2941 121),(R (R Z4516 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5275 u42 42) u106 106) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),(R Z6538 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R (R Z7536 u31 31) u47 47),Z2230,Z2230⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R (R Z5663 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1418 u60 60),(R Z6866 u47 47),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2585,(R Z7827 u47 47),Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z5998,(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1802,Z7087,Z1802,Z1802⟩,(R u120 (R u117 Z2780 117) 120),(R (R Z4186 u86 86) u127 127)⟩,⟨⟨(R u4 Z986 4),(R Z6274 u77 77),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,(R Z7303 u77 77),Z1972,Z1972⟩,(R u57 Z3014 57),(R (R (R Z4581 u42 42) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4730 u126 126) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z6350,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2024,(R (R Z7395 u47 47) u77 77),Z2024,Z2024⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z225 u77 77),(R (R (R Z5381 u42 42) u106 106) u127 127),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1316,(R Z6618 u47 47),Z1316,Z1316⟩,⟨(R Z2316 u47 47),(R Z7644 u30 30),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3503⟩,⟨⟨Z529,(R (R (R Z5759 u42 42) u106 106) u126 126),Z529,Z529⟩,⟨(R Z1498 u77 77),(R Z6924 u77 77),(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2662,Z3778⟩,⟨⟨(R u65 Z849 65),(R Z6090 u47 47),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z7190,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 (R u120 Z2899 120) 128),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5149 u42 42) u86 86) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1157,Z6422,Z1157,Z1157⟩,⟨(R u120 Z2066 120),(R Z7453 u31 31),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z329 u79 79),(R Z5463 u127 127),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1340,(R Z6690 u47 47),Z1340,Z1340⟩,⟨Z2356,(R (R Z7735 u30 30) u31 31),Z2356,Z2356⟩,Z3581⟩,⟨⟨(R u4 Z564 4),Z5802,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),Z6965,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2724 53),Z3861⟩,⟨⟨Z914,Z6150,Z914,Z914⟩,⟨(R u117 Z1903 117),(R Z7228 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2929 57),Z4387⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5192 u86 86) u126 126) u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,Z6486,Z1180,Z1180⟩,⟨(R Z2212 u47 47),(R Z7483 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3353⟩,⟨⟨(R u68 Z365 68),(R (R Z5543 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1386,(R Z6784 u31 31),Z1386,Z1386⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7788 u31 31) u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3637⟩,⟨⟨(R u78 Z689 78),(R (R Z5868 u126 126) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1762 u106 106),Z7042,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2745 117),Z3886⟩,⟨⟨Z964,(R Z6222 u47 47),Z964,Z964⟩,⟨Z1948,Z7281,Z1948,Z1948⟩,(R u121 Z2945 121),(R Z4547 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5296 u112 112) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1265 121),(R Z6554 u30 30),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2235,Z7567,Z2235,Z2235⟩,Z3420⟩,⟨⟨(R u65 Z422 65),(R (R Z5667 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1430 124),Z6884,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2602,(R Z7843 u47 47),Z2602,Z2602⟩,Z3725⟩,⟨⟨(R u15 Z710 15),Z6014,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1815,(R (R Z7128 u30 30) u31 31),Z1815,Z1815⟩,(R u53 Z2819 53),Z4212⟩,⟨⟨(R u68 Z999 68),(R Z6286 u77 77),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,(R (R Z7317 u47 47) u77 77),Z1976,Z1976⟩,(R u124 (R u121 Z3029 121) 124),(R (R (R Z4585 u42 42) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5078 u42 42) u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z6366 u31 31),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2028,Z7409,Z2028,Z2028⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z250 u14 14),(R Z5395 u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1322,Z6634,Z1322,Z1322⟩,⟨(R Z2321 u47 47),(R Z7648 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3530⟩,⟨⟨Z543,(R (R (R Z5766 u42 42) u106 106) u126 126),Z543,Z543⟩,⟨Z1590,(R (R Z6929 u47 47) u77 77),Z1590,Z1590⟩,(R Z2690 u60 60),Z3793⟩,⟨⟨Z864,(R Z6106 u77 77),Z864,Z864⟩,⟨(R u68 Z1860 68),Z7194,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u128 (R u120 Z2903 120) 128),Z4325⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R (R Z5155 u42 42) u86 86) u106 106) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1163,(R Z6440 u47 47),Z1163,Z1163⟩,⟨Z2083,(R Z7457 u31 31),Z2083,Z2083⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨Z334,(R (R Z5467 u42 42) u106 106),Z334,Z334⟩,⟨(R Z1364 u31 31),Z6733,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2438,(R (R Z7745 u30 30) u47 47),Z2438,Z2438⟩,Z3591⟩,⟨⟨(R u68 Z580 68),(R (R Z5822 u112 112) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),(R Z6979 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2729 53),Z3874⟩,⟨⟨Z926,Z6162,Z926,Z926⟩,⟨(R u117 Z1911 117),(R (R Z7248 u30 30) u31 31),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2933 121),Z4472⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5234 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1193 32),Z6506,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2220,Z7501,Z2220,Z2220⟩,Z3372⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5549 u42 42) u106 106) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,(R Z6819 u30 30),Z1390,Z1390⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7805 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩,⟨⟨(R u78 Z693 78),(R Z5966 u77 77),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1773,(R Z7054 u77 77),Z1773,Z1773⟩,(R u117 Z2750 117),(R Z4148 u86 86)⟩,⟨⟨Z969,(R Z6238 u77 77),Z969,Z969⟩,⟨Z1955,(R Z7293 u77 77),Z1955,Z1955⟩,(R u57 Z2955 57),(R (R Z4556 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5305 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),(R Z6576 u31 31),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R Z7585 u47 47),Z2239,Z2239⟩,Z3430⟩,⟨⟨Z440,(R (R Z5692 u112 112) u127 127),Z440,Z440⟩,⟨Z1447,Z6905,Z1447,Z1447⟩,Z2611,Z3730⟩,⟨⟨Z758,Z6030,Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z7174 u77 77),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4250 u127 127)⟩,⟨⟨(R u68 Z1008 68),Z6306,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2005,(R (R Z7340 u47 47) u77 77),Z2005,Z2005⟩,(R u128 (R u124 Z3083 124) 128),(R Z4647 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4686 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1016 68),Z6322,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,(R (R Z7362 u31 31) u77 77),Z2013,Z2013⟩,(R u124 Z3088 124)⟩,⟨⟨(R u1 Z180 1),(R (R Z5330 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1282,(R (R Z6592 u31 31) u47 47),Z1282,Z1282⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z7609 u47 47),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,Z3465⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5716 u42 42) u106 106) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1474,Z6911,Z1474,Z1474⟩,Z2639,Z3741⟩,⟨⟨(R u32 Z778 32),Z6054,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1833 4),(R Z7181 u77 77),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2848 117),(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),Z6386,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2045,Z7428,Z2045,Z2045⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z281,(R Z5410 u126 126),Z281,Z281⟩,⟨Z1330,Z6658,Z1330,Z1330⟩,⟨(R Z2344 u77 77),(R (R Z7694 u30 30) u47 47),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3550⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z5773 u42 42) u106 106) u112 112) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1623 32),(R Z6937 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u124 (R u120 Z2697 120) 124),Z3801⟩,⟨⟨Z888,Z6126,Z888,Z888⟩,⟨Z1871,(R Z7199 u47 47),Z1871,Z1871⟩,(R u57 Z2917 57),(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5170 u86 86) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1169,(R Z6458 u31 31),Z1169,Z1169⟩,⟨(R u121 Z2125 121),(R Z7465 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3331⟩,⟨⟨(R u4 Z345 4),(R Z5501 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1372,Z6749,Z1372,Z1372⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R Z7766 u30 30) u47 47),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3614⟩,⟨⟨(R u68 Z589 68),(R (R Z5841 u112 112) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1734 u42 42),Z7016,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2738 117),Z3879⟩,⟨⟨Z942,Z6186,Z942,Z942⟩,⟨Z1931,(R (R Z7262 u31 31) u47 47),Z1931,Z1931⟩,(R u121 Z2938 121),Z4496⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5268 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z6524 u47 47),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2225,Z7520,Z2225,Z2225⟩,Z3382⟩,⟨⟨Z387,(R (R Z5571 u112 112) u127 127),Z387,Z387⟩,⟨(R u32 Z1395 32),(R Z6852 u31 31),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2576,(R Z7820 u47 47),Z2576,Z2576⟩,Z3684⟩,⟨⟨(R u78 Z698 78),Z5986,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1790,Z7077,Z1790,Z1790⟩,(R u53 Z2761 53),(R (R Z4181 u86 86) u126 126)⟩,⟨⟨(R u4 Z980 4),(R (R Z6258 u31 31) u77 77),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,(R Z7299 u77 77),Z1966,Z1966⟩,(R u57 Z3011 57),(R (R Z4569 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4702 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z6338 u47 47),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2021,(R (R Z7368 u31 31) u77 77),Z2021,Z2021⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5375 u42 42) u106 106) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1311 u30 30),Z6606,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2278 124),(R Z7633 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3496⟩,⟨⟨(R u15 Z505 15),(R (R Z5753 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1495,(R Z6920 u77 77),Z1495,Z1495⟩,Z2658,Z3762⟩,⟨⟨(R u65 Z840 65),Z6077,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z7186 u77 77),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u128 (R u120 Z2896 120) 128),Z4292⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5141 u86 86) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,(R Z6414 u31 31),Z1135,Z1135⟩,⟨(R Z2056 u56 56),(R Z7441 u47 47),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z317,(R (R Z5444 u42 42) u106 106),Z317,Z317⟩,⟨Z1337,(R Z6678 u47 47),Z1337,Z1337⟩,⟨Z2348,Z7728,Z2348,Z2348⟩,Z3572⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6942,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u124 (R u120 Z2709 120) 124),Z3830⟩,⟨⟨Z905,Z6138,Z905,Z905⟩,⟨(R u53 Z1881 53),(R Z7212 u47 47),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u57 Z2922 57),Z4380⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5182 u86 86) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,Z6474,Z1177,Z1177⟩,⟨Z2189,Z7475,Z2189,Z2189⟩,Z3341⟩,⟨⟨(R u4 Z352 4),(R Z5540 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1377,(R (R Z6770 u31 31) u77 77),Z1377,Z1377⟩,⟨Z2472,(R Z7783 u31 31),Z2472,Z2472⟩,Z3632⟩,⟨⟨Z618,(R Z5855 u126 126),Z618,Z618⟩,⟨Z1750,(R Z7031 u47 47),Z1750,Z1750⟩,(R u117 Z2742 117),Z3883⟩,⟨⟨Z956,Z6206,Z956,Z956⟩,⟨Z1941,(R Z7275 u47 47),Z1941,Z1941⟩,(R u121 Z2942 121),Z4520⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),(R Z6542 u30 30),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,(R Z7543 u47 47),Z2232,Z2232⟩,Z3415⟩,⟨⟨(R u1 Z405 1),(R (R Z5664 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1423,(R Z6871 u47 47),Z1423,Z1423⟩,⟨Z2598,(R Z7834 u47 47),Z2598,Z2598⟩,Z3718⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z6002,(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1808,(R Z7104 u47 47),Z1808,Z1808⟩,(R u120 (R u117 Z2782 117) 120),(R (R Z4188 u86 86) u127 127)⟩,⟨⟨(R u4 Z987 4),(R Z6278 u77 77),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,(R (R Z7304 u47 47) u77 77),Z1973,Z1973⟩,(R u57 Z3015 57),(R (R (R Z4582 u42 42) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5071 u86 86) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),Z6354,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2025,Z7398,Z2025,Z2025⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z228,Z5384,Z228,Z228⟩,⟨Z1317,(R Z6620 u47 47),Z1317,Z1317⟩,⟨(R Z2318 u47 47),(R Z7645 u30 30),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3505⟩,⟨⟨Z535,(R (R (R Z5760 u42 42) u106 106) u127 127),Z535,Z535⟩,⟨(R Z1499 u77 77),(R Z6925 u77 77),(R Z1499 u77 77),(R Z1499 u77 77)⟩,Z2663,Z3780⟩,⟨⟨(R u65 Z851 65),(R Z6092 u47 47),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),Z7191,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 (R u120 Z2900 120) 128),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z5150 u42 42) u86 86) u106 106) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1158,Z6426,Z1158,Z1158⟩,⟨(R u120 Z2068 120),(R Z7454 u31 31),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z330,(R (R Z5464 u42 42) u106 106),Z330,Z330⟩,⟨Z1341,(R Z6692 u47 47),Z1341,Z1341⟩,⟨Z2362,(R (R Z7736 u30 30) u31 31),Z2362,Z2362⟩,Z3585⟩,⟨⟨(R u4 Z566 4),(R Z5809 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1692 65),(R Z6968 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2725 53),Z3866⟩,⟨⟨(R Z915 u86 86),Z6154,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1905 117),(R Z7229 u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2930 121),Z4391⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z5207 u127 127),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1181,(R Z6494 u30 30),Z1181,Z1181⟩,⟨(R Z2215 u47 47),(R Z7486 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3355⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5544 u42 42) u106 106) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1387,Z6787,Z1387,Z1387⟩,⟨(R Z2480 u64 64),(R (R Z7791 u31 31) u47 47),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3641⟩,⟨⟨(R u78 Z690 78),Z5954,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1763 u106 106),(R Z7044 u31 31),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2747 117),(R Z4132 u86 86)⟩,⟨⟨Z966,(R Z6224 u47 47),Z966,Z966⟩,⟨Z1951,Z7285,Z1951,Z1951⟩,Z2946,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5297 u112 112) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),(R (R Z6560 u30 30) u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,(R Z7568 u30 30),Z2236,Z2236⟩,Z3422⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5670 u42 42) u106 106) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1435 124),(R Z6901 u77 77),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2604,Z3726⟩,⟨⟨(R u15 Z716 15),(R Z6018 u47 47),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1816,(R (R Z7142 u31 31) u47 47),Z1816,Z1816⟩,(R u53 Z2820 53),(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6294,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,(R (R Z7329 u47 47) u77 77),Z1977,Z1977⟩,(R u121 Z3039 121),(R (R (R Z4586 u42 42) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5086 u86 86) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z6370,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,(R Z7420 u47 47),Z2029,Z2029⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z251,(R Z5396 u127 127),Z251,Z251⟩,⟨Z1325,(R Z6642 u47 47),Z1325,Z1325⟩,⟨Z2322,(R (R Z7649 u30 30) u47 47),Z2322,Z2322⟩,Z3531⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5767 u42 42) u106 106) u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6930 u77 77),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2691 u56 56) u60 60),Z3795⟩,⟨⟨Z879,Z6110,Z879,Z879⟩,⟨(R u68 Z1862 68),Z7195,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2904 120),Z4327⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R (R Z5156 u42 42) u86 86) u106 106) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1164,Z6442,Z1164,Z1164⟩,⟨(R u57 Z2095 57),(R (R Z7458 u31 31) u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5471 u42 42) u106 106) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1367 u31 31),Z6734,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R Z7751 u30 30) u47 47),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3594⟩,⟨⟨(R u68 Z581 68),Z5823,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1703 65),(R (R Z6992 u30 30) u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2732 53),Z3875⟩,⟨⟨Z935,(R Z6170 u77 77),Z935,Z935⟩,⟨(R u117 Z1913 117),(R (R Z7254 u30 30) u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2934 121),(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5248 u42 42) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 Z1196 32),Z6510,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2221,(R Z7502 u30 30),Z2221,Z2221⟩,Z3373⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5550 u42 42) u106 106) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,Z6823,Z1391,Z1391⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7806,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩,⟨⟨(R u78 Z694 78),Z5970,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1782,(R (R Z7065 u47 47) u77 77),Z1782,Z1782⟩,(R u117 Z2751 117),(R (R (R Z4150 u42 42) u86 86) u106 106)⟩,⟨⟨Z970,(R Z6242 u77 77),Z970,Z970⟩,⟨Z1961,(R Z7294 u77 77),Z1961,Z1961⟩,(R u124 (R u121 Z2974 121) 124),(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5312 u126 126) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),(R Z6578 u31 31),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z7586,Z2240,Z2240⟩,Z3441⟩,⟨⟨(R Z461 u14 14),(R (R Z5709 u42 42) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z6907 u30 30),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,Z2613,Z3732⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z6034,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u4 Z1825 4),(R Z7176 u77 77),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4252 u127 127)⟩,⟨⟨(R u68 Z1010 68),(R Z6310 u30 30),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,(R (R Z7350 u47 47) u77 77),Z2007,Z2007⟩,(R u128 (R u124 Z3084 124) 128),(R Z4651 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4690 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,Z6326,Z1018,Z1018⟩,⟨Z2014,(R (R Z7364 u31 31) u77 77),Z2014,Z2014⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u1 Z186 1),(R (R Z5353 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1288,(R Z6594 u31 31),Z1288,Z1288⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7615 u47 47),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3491⟩,⟨⟨(R u78 Z478 78),(R Z5731 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1475,Z6912,Z1475,Z1475⟩,Z2647,Z3756⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z6062 u30 30),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1834 4),(R Z7182 u77 77),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u128 (R u120 Z2890 120) 128),(R (R Z4276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5113 u86 86) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),Z6394,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2052,(R Z7431 u47 47),Z2052,Z2052⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z301 15),(R Z5411 u127 127),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1334,(R Z6664 u47 47),Z1334,Z1334⟩,⟨(R Z2345 u77 77),(R (R Z7702 u31 31) u47 47),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3551⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5777 u42 42) u106 106) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z6938,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,(R u124 Z2700 124),Z3803⟩,⟨⟨Z890,(R Z6130 u30 30),Z890,Z890⟩,⟨(R u53 Z1874 53),Z7200,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2918 57),Z4352⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5171 u86 86) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,Z6462,Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z7470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335⟩,⟨⟨(R u4 Z346 4),(R (R Z5508 u126 126) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1373,(R Z6755 u31 31),Z1373,Z1373⟩,⟨Z2465,(R Z7772 u31 31),Z2465,Z2465⟩,Z3615⟩,⟨⟨(R u68 Z590 68),(R (R Z5842 u112 112) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1735,Z7023,Z1735,Z1735⟩,(R u117 Z2739 117),Z3880⟩,⟨⟨Z943,Z6190,Z943,Z943⟩,⟨Z1935,(R Z7263 u31 31),Z1935,Z1935⟩,(R u121 Z2939 121),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5269 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,Z6526,Z1235,Z1235⟩,⟨Z2226,(R (R Z7522 u30 30) u31 31),Z2226,Z2226⟩,Z3384⟩,⟨⟨(R u1 Z389 1),(R Z5575 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1400 32),(R (R Z6853 u31 31) u47 47),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2581,Z7821,Z2581,Z2581⟩,Z3689⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z5990 u30 30),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1796,Z7078,Z1796,Z1796⟩,(R u53 Z2762 53),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u4 Z982 4),(R Z6262 u77 77),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,(R Z7300 u77 77),Z1968,Z1968⟩,(R u57 Z3012 57),(R (R Z4570 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4704 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R Z6340 u47 47),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2022,(R (R Z7385 u47 47) u77 77),Z2022,Z2022⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z213 65),(R (R Z5376 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1313 u30 30),Z6610,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7641,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3498⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5754 u42 42) u106 106) u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1496 u77 77),(R (R Z6922 u30 30) u77 77),(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2660,Z3763⟩,⟨⟨(R u65 Z843 65),Z6078,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z7188,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2897 120),Z4296⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5146 u86 86) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1151 u31 31),(R Z6416 u31 31),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u120 Z2059 120),(R (R Z7444 u30 30) u31 31),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z323,Z5456,Z323,Z323⟩,⟨Z1338,(R Z6680 u47 47),Z1338,Z1338⟩,⟨Z2350,(R (R Z7733 u30 30) u31 31),Z2350,Z2350⟩,Z3574⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5788 u42 42) u106 106) u126 126) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6943 u47 47),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u124 (R u120 Z2710 120) 124),Z3837⟩,⟨⟨(R Z911 u86 86),Z6142,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1885 53),Z7220,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2927 57),(R (R Z4382 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5185 u86 86) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z6478,Z1178,Z1178⟩,⟨Z2198,(R Z7476 u47 47),Z2198,Z2198⟩,Z3351⟩,⟨⟨(R u4 Z353 4),(R Z5541 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1384,(R (R Z6776 u47 47) u77 77),Z1384,Z1384⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7784 u31 31) u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3633⟩,⟨⟨Z619,(R Z5856 u127 127),Z619,Z619⟩,⟨(R Z1760 u106 106),Z7038,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2743 117),Z3884⟩,⟨⟨Z958,Z6210,Z958,Z958⟩,⟨Z1942,Z7279,Z1942,Z1942⟩,(R u121 Z2943 121),Z4535⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5283 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1253 57),(R Z6546 u30 30),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2233,Z7562,Z2233,Z2233⟩,Z3417⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5665 u42 42) u106 106) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1424 124),(R Z6878 u47 47),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2600,Z7835,Z2600,Z2600⟩,Z3719⟩,⟨⟨(R u15 Z706 15),Z6006,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1813,(R Z7108 u30 30),Z1813,Z1813⟩,(R u117 Z2785 117),Z4196⟩,⟨⟨(R u4 Z989 4),(R (R Z6282 u47 47) u77 77),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,(R Z7305 u77 77),Z1974,Z1974⟩,(R u124 (R u121 Z3027 121) 124),(R (R (R Z4583 u42 42) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5072 u86 86) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),Z6358,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,Z7399,Z2026,Z2026⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z244,Z5391,Z244,Z244⟩,⟨Z1319,Z6622,Z1319,Z1319⟩,⟨(R Z2319 u47 47),(R Z7646 u30 30),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3506⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5761 u42 42) u106 106) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u78 Z1532 78),(R Z6926 u77 77),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2665,Z3787⟩,⟨⟨(R u65 Z854 65),Z6094,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z7192 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2901 120),Z4316⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5151 u42 42) u86 86) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1160,Z6430,Z1160,Z1160⟩,⟨(R u120 Z2072 120),(R Z7455 u31 31),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R Z332 u79 79),(R (R Z5465 u42 42) u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1349,Z6694,Z1349,Z1349⟩,⟨(R u78 Z2383 78),(R (R (R Z7738 u30 30) u31 31) u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3586⟩,⟨⟨(R u68 Z574 68),(R (R Z5816 u126 126) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1694 65),(R Z6972 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2726 53),Z3868⟩,⟨⟨(R Z916 u86 86),(R Z6158 u47 47),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1907 117),(R Z7235 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2931 121),(R Z4416 u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5211,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,(R Z6498 u31 31),Z1182,Z1182⟩,⟨Z2216,(R Z7498 u47 47),Z2216,Z2216⟩,Z3357⟩,⟨⟨(R u68 Z367 68),(R (R Z5545 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1388,(R Z6790 u47 47),Z1388,Z1388⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7794 u31 31) u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3642⟩,⟨⟨(R u78 Z691 78),Z5958,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1764 u106 106),Z7048,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2748 117),(R Z4136 u86 86)⟩,⟨⟨Z967,Z6226,Z967,Z967⟩,⟨Z1952,(R Z7287 u47 47),Z1952,Z1952⟩,(R u57 Z2951 57),(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5301 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R Z6562 u30 30),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R Z7575 u47 47),Z2237,Z2237⟩,Z3424⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 Z1436 124),Z6902,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2607,Z3727⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z6020 u47 47),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1817,(R Z7160 u47 47),Z1817,Z1817⟩,(R u53 Z2821 53),(R (R Z4216 u42 42) u106 106)⟩,⟨⟨(R u68 Z1004 68),Z6298,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,(R (R Z7333 u30 30) u77 77),Z1984,Z1984⟩,(R u121 Z3040 121),(R (R (R Z4587 u42 42) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5087 u86 86) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z6374,Z1088,Z1088⟩,⟨Z2030,Z7421,Z2030,Z2030⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z263 78),(R (R Z5402 u112 112) u127 127),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1326,(R Z6644 u47 47),Z1326,Z1326⟩,⟨Z2323,(R Z7650 u30 30),Z2323,Z2323⟩,Z3534⟩,⟨⟨(R Z545 u79 79),(R (R (R Z5768 u42 42) u106 106) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6933,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R (R Z2692 u56 56) u60 60),Z3797⟩,⟨⟨Z882,Z6114,Z882,Z882⟩,⟨(R u68 Z1863 68),Z7196,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u128 (R u120 Z2905 120) 128),Z4328⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5158 u86 86) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1165,Z6450,Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R Z7459 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1368,Z6740,Z1368,Z1368⟩,⟨(R (R Z2449 u79 79) u112 112),(R (R Z7756 u30 30) u47 47),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3595⟩,⟨⟨(R u68 Z583 68),(R Z5826 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1706,(R (R Z6998 u30 30) u47 47),Z1706,Z1706⟩,(R u53 Z2735 53),Z3876⟩,⟨⟨Z938,Z6174,Z938,Z938⟩,⟨(R u117 Z1914 117),(R Z7257 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2935 121),(R (R Z4476 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5258 u42 42) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1205 u56 56),Z6514,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2222,Z7510,Z2222,Z2222⟩,Z3375⟩,⟨⟨(R u68 Z377 68),(R Z5564 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1392,(R Z6826 u47 47),Z1392,Z1392⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7810,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩,⟨⟨(R u78 Z695 78),Z5974,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1787,Z7071,Z1787,Z1787⟩,(R u117 Z2752 117),(R (R Z4164 u86 86) u112 112)⟩,⟨⟨(R u4 Z973 4),(R Z6246 u77 77),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,(R Z7295 u77 77),Z1962,Z1962⟩,(R u124 (R u121 Z2976 121) 124),(R (R (R Z4564 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5316,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),(R Z6580 u31 31),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R (R Z7588 u30 30) u31 31),Z2241,Z2241⟩,Z3445⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5710 u42 42) u106 106) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6908 u31 31),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2623,Z3733⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6038 u77 77),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u4 Z1827 4),(R (R Z7178 u30 30) u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 (R u117 Z2836 117) 120),Z4256⟩,⟨⟨(R u68 Z1012 68),(R Z6314 u31 31),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2008,(R (R (R Z7353 u30 30) u31 31) u77 77),Z2008,Z2008⟩,(R u128 (R u124 Z3085 124) 128),(R Z4656 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22322 ok22322)
