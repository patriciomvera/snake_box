import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32722 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 8560181070686570725444) (lf 90117)) (node (lf 15503581351) (lf 1135039056419192944) (lf 15503581351) (lf 15503581351)) (node (lf 5973286981) (lf 9298194964217533874272) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 999887087736193038) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 9298239971626505338924) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988943) (lf 1022401787874983958) (lf 14966988943) (lf 14966988943)) (node (lf 909415) (lf 7674539171474529533974) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 1035926879268028468) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834789) (lf 9298077846437966217268) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106488855) (lf 124806381404208) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 990888685782564896) (lf 16980549813) (lf 16980549813))) (node (node (lf 87971266199692) (lf 1135024762163740679) (lf 87971266199692) (lf 87971266199692)) (node (lf 1126002723126591642) (lf 963882477154910284) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025195735) (lf 6051198665889813790732) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 8560118003799113007142) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 7896017206044386557996) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1022399588180606988) (lf 1663051) (lf 1663051)) (node (lf 131957033337000) (lf 990896381156114446) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 13624270987) (lf 918828887084204039) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 837765196256067630) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 1022421579353014298) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194289) (lf 999890386807996438) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256777027746147745798) (lf 981886979388424197) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 1035926877187637300) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 138003608961080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 990899680899006496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288063580436119574) (lf 119855828107354) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1564847) (lf 1080976068271964236) (lf 1564847) (lf 1564847)) (node (lf 15101321433) (lf 990882087370522636) (lf 15101321433) (lf 15101321433)) (node (lf 3309863) (lf 1044931877553012784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 9297996777246626889772) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 1022398488803180558) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 990879888884105236) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 1135001672419213319) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 8486484154289517969454) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 1022425977802244128) (lf 123709085556937) (lf 123709085556937)) (node (lf 974899) (lf 999917874599100438) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1135009369739460666) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287270054) (lf 918836586618650682) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123159866687688) (lf 124809469476926) (lf 123159866687688) (lf 123159866687688)) (node (lf 210014640652350) (lf 999895885305741348) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 11208532131) (lf 123154362990688) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1008923972329013334) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 999917873928011788) (lf 843875) (lf 843875)) (node (lf 3227961) (lf 936849882932019256) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204817) (lf 3424633) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 1022399588717477908) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 7674674278363839266836) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 95666438078510) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 9298239972726016966702) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 1022431475628900388) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 990910675612794906) (lf 2056371) (lf 2056371))) (node (node (lf 14698111123) (lf 112159246712908) (lf 14698111123) (lf 14698111123)) (node (lf 1515673) (lf 8486511182484352008250) (lf 1515673) (lf 1515673)) (node (lf 122610245001371) (lf 138003474939984) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7969876235535350530084) (lf 3211529) (lf 3211529))) (node (node (lf 774711505958748292) (lf 138547525812324) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12027736542807803314182) (lf 1035947767908565082) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 5903651735997144842254) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 120959432949820) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3490135) (lf 122060556238916) (lf 155655)) (node (lf 3288670247) (lf 138547391594616) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1080990361923141732) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 7305658328797149446158) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646761) (lf 112159246352389) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 8043591159733843034158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845511) (lf 1022424877619511318) (lf 16040845511) (lf 16040845511)) (node (lf 1974511) (lf 6789122477532624715798) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 98964099989509) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 963869284357554228) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 124809335144496) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 7674674284960909033504) (lf 8121147495) (lf 8121147495))) (node (node (lf 120956615032972) (lf 119855693725786) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570860077) (lf 9298122895628379537484) (lf 68723570860077) (lf 68723570860077)) (node (lf 123160269373654) (lf 7674521151578461880332) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490079) (lf 7969885243834116915238) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 8486313016404165951532) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 1022408384273760268) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 7969885230639977381902) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 94564711235591) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 8265060175009817395246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 124809334964250) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177905) (lf 990893083158052886) (lf 16175177905) (lf 16175177905))) (node (node (lf 1677910037) (lf 1035930175722176517) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 8855473082258443518004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901719) (lf 118753900298300) (lf 8120901719) (lf 8120901719)) (node (lf 2056379) (lf 8560226086891635212320) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 1135026961925505114) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 1035940072535146572) (lf 1564857) (lf 1564857)) (node (lf 123709890961617) (lf 999895883695128588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 7305793455477668479024) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 918828888695078956) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1022407284896333838) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 7010501419716539875348) (lf 1958059) (lf 1958059))) (node (node (lf 11745239183) (lf 837765197128482862) (lf 11745239183) (lf 11745239183)) (node (lf 11879702673) (lf 1008901980754280494) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579089) (lf 124809335013408) (lf 132505178579089) (lf 132505178579089)) (node (lf 13651122103079349665842) (lf 6789122479731647971354) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14563877013) (lf 112159112331340) (lf 14563877013) (lf 14563877013)) (node (lf 1107989973884518550) (lf 963872581550260282) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1008925627905540248) (lf 1022431477776384068) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072817) (lf 7674674287159932289060) (lf 2072817) (lf 2072817))) (node (node (lf 8338730055520019054755) (lf 126450683117573) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778593349) (lf 117655798054998) (lf 6778593349) (lf 6778593349)) (node (lf 1859779) (lf 5682272792713718054926) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 990899682509619256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 1008900881242652716) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 1022413882368851988) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 936830091722719252) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 837768495663366196) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 8043618184630142189620) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 1044959919126413348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 6493992592248802672672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868939) (lf 117656670470230) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638710399003) (lf 1035930175722520634) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 124809335472216) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 7969930278730879074340) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 126451891093509) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8855473103149164445786) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 7674539167076483022862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 1044953867785797692) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 990910679236673616) (lf 286731)) (node (lf 3825541157) (lf 7527055302971760164908) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1135039055815114852) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487591464) (lf 7969786151448175050766) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885787659) (lf 783720902088310828) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510351) (lf 810743598491795502) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480043151502) (lf 124809334931478) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958063) (lf 7674566193072293806102) (lf 1958063) (lf 1958063))) (node (node (lf 1220629) (lf 1135006070465789957) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 8486484157588052852788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881943) (lf 124806918275128) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 855771894291857440) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128795) (lf 1035947769988956250) (lf 4228128795) (lf 4228128795)) (node (lf 1423205656064065580) (lf 8855419052257054507084) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 193520556769312) (lf 999887087601975308) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277089) (lf 7010591507102250238000) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 7527109346167288709164) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1022421578413490188) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 999917874062229518) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9298077843139431333934) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 1022407286104293408) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 990896381692985366) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 1080966172666970117) (lf 2214797333) (lf 2214797333)) (node (lf 12819308711) (lf 9298239976024551850036) (lf 12819308711) (lf 12819308711)) (node (lf 8120967257) (lf 16846143548) (lf 8120967257) (lf 8120967257)) (node (lf 208915598835772) (lf 122060555943968) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1319065) (lf 123154362826848) (lf 1319065) (lf 1319065)) (node (lf 12416589985) (lf 1135019264605880396) (lf 12416589985) (lf 12416589985)) (node (lf 123709890896033) (lf 7969849200743446724620) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244337) (lf 8560181059691454447664) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 9298077842039919706156) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 1022424877082640398) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056363) (lf 999889287162134548) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 981880385204600878) (lf 2214731791) (lf 2214731791)) (node (lf 16174686381) (lf 1035923578652753966) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1044959918857977888) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 990879889286758426) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 1035940073407561804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405154423310975000) (lf 9298122885732774887482) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 190221619183642) (lf 1044959921273897028) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162371) (lf 882795691481989156) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 131948912345095) (lf 55528357437477) (lf 55528357437477)) (node (lf 918844288368394372) (lf 9298194958719975735382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 6789077437138304417806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195197) (lf 999917876880801848) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 1062946280693907620) (lf 1035922479141126188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 1022421578950361108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177901) (lf 7674728321559367811092) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 918833289090400308) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 837768494790950964) (lf 1466531) (lf 1466531)) (node (lf 1531287650886631492) (lf 1022424878693253158) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 991349) (lf 7674593220167616217120) (lf 991349) (lf 991349))) (node (node (lf 14832378011) (lf 1080981565829988359) (lf 14832378011) (lf 14832378011)) (node (lf 11584834534455804051482) (lf 8855473085556978401338) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305051) (lf 1044959922616074328) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 999917875538624548) (lf 3293453) (lf 3293453))) (node (node (lf 10847144904496058220550) (lf 1135033558861054054) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503909063) (lf 9298239996915272777818) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 6493974567954688507918) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 990906279982137406) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 122060556402776) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 8855220876281263800364) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1135033558257041510) (lf 14564335817) (lf 14564335817)) (node (lf 131957033582760) (lf 990893082621181966) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 11476770955) (lf 810742494416699399) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 8264979110216524578862) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 1022405086678351898) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 8560009908611962896406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 1008905279289163828) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1022431476971077688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 7969849211738563002400) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1812127759) (lf 1080983766396960858) (lf 1812127759) (lf 1812127759)) (node (lf 516155) (lf 8855446073854818779212) (lf 516155) (lf 516155)) (node (lf 123710025212113) (lf 7231862344203410636812) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260709) (lf 882802288551755824) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3228009) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 837764095402262572) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 124809334849548) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 1044957168870948878) (lf 1958125) (lf 1958125))) (node (node (lf 11611021453) (lf 1080958477629521964) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672337) (lf 963865985822670894) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206729) (lf 1022418281220735008) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 999907978994302998) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 102263642062906) (lf 5972959257) (lf 5972959257)) (node (lf 12819259559) (lf 8265060181606887161914) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769417) (lf 1022431477373730878) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549853) (lf 6789194542823244169252) (lf 16980549853) (lf 16980549853))) (node (node (lf 1335331) (lf 1080987064797626464) (lf 1335331) (lf 1335331)) (node (lf 104465954111648) (lf 981902374564741206) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101272225) (lf 8560172032700990390284) (lf 15101272225) (lf 15101272225)) (node (lf 3424565) (lf 990910677089189936) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3539315) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651620) (lf 963864886311043116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 124809334865934) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194661) (lf 792714902304587796) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 95664222879751) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 8855473078959908634670) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 679955) (lf 124805576097828) (lf 679955) (lf 679955)) (node (lf 2023635) (lf 855768595756974106) (lf 2023635) (lf 2023635))) (node (node (lf 3959644171) (lf 1080976069681348684) (lf 3959644171) (lf 3959644171)) (node (lf 1515701) (lf 8855419042361449857082) (lf 1515701) (lf 1515701)) (node (lf 122610379350227) (lf 124809469542470) (lf 122610379350227) (lf 122610379350227)) (node (lf 3416479) (lf 122056797028388) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063587) (lf 9060679780) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 1008926170010091610) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7674521152677973508110) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 882809985133166652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 1062946280693858444) (lf 8855473077860397006892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027415695) (lf 124809334915092) (lf 14027415695) (lf 14027415695)) (node (lf 1957999) (lf 5903651740395191353366) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 1008905279020367879) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8265060178308352278580) (lf 1482805) (lf 1482805)) (node (lf 1531287650483863572) (lf 124809335062566) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8389566517) (lf 7010555469509138186272) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805747853) (lf 117655797940231) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 9298239979323086733370) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 127558584352872) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 7969786164642314584102) (lf 3195157) (lf 3195157))) (node (node (lf 15503532199) (lf 131950321795184) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 123153356193888) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 7305631307199385174030) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375445) (lf 122060556189758) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 8560226106682844512324) (lf 155653)) (node (lf 8486285992611741450374) (lf 1135039055815114759) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1080987063925211232) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 8560009904213916385294) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 1135001672419835948) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040730767) (lf 1022405086409916438) (lf 16040730767) (lf 16040730767)) (node (lf 7449927727) (lf 990876590483390486) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 1035926877187244039) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834773) (lf 8265105214304626065460) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713788998) (lf 1022424879364341808) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16913440948) (lf 999895885037305888) (lf 16913440948) (lf 16913440948))) (node (node (lf 990879889287708812) (lf 1135024762902249558) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227823600260169882) (lf 8486466156383682871372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 6493920523659648335884) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 120957419618342) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 5167996995) (lf 1022401787203895308) (lf 5167996995) (lf 5167996995)) (node (lf 909421) (lf 999903580410855438) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 963864884028997637) (lf 11476885643) (lf 11476885643)) (node (lf 131404458745999) (lf 9297996778346138517550) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192721) (lf 1022424877887946778) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 7010555464011580047382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642899) (lf 981886982274367546) (lf 14429642899) (lf 14429642899)) (node (lf 828761849185206420) (lf 1080962874132430900) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 1044959920468590648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 7674737335355692335136) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1288063580436119566) (lf 1135026961187028997) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12819325103) (lf 112158239916108) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 999889286625263628) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 7969849220534656024624) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3506539) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 7896125292435443646508) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 1022399588314824718) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 999887088138846228) (lf 1958115) (lf 1958115))) (node (node (lf 3154255887) (lf 1135001673158066220) (lf 3154255887) (lf 3154255887)) (node (lf 11879702701) (lf 8855419035764380090414) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 1022431475360464928) (lf 132505178579145) (lf 132505178579145)) (node (lf 811091) (lf 122060555862038) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 963882479503720524) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287270038) (lf 9298077849736501100602) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008925627905540248) (lf 138003609010238) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25636552766) (lf 8560081973902582349860) (lf 25636552766) (lf 25636552766))) (node (node (lf 11476967587) (lf 1135030259721961477) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 9298167937122211463254) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 122060555780108) (lf 811075) (lf 811075)) (node (lf 3277113) (lf 120958627577912) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335889) (lf 3449251) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1022405086275698708) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7969822183543728963604) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 95666572296238) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 1135002771931463726) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 1022435873675477028) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 999917874867535898) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1135019265209892940) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 8855446063959214129210) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 124809469624400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 990899681167441956) (lf 3227913) (lf 3227913))) (node (node (lf 810740302977712260) (lf 1080990361923141637) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217821732469624815622) (lf 1080983764853358682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 6789095451536813932558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 120960238354492) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286727) (lf 3227993) (lf 1044956072983199812) (lf 286727)) (node (lf 3825541159) (lf 138546787581959) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 126451891093604) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 7969741115451901263886) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767374980) (lf 117656804573189) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 8264952088618760306734) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966907023) (lf 1022425977131155478) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 720658407778156566) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 98964972961844) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 9298122882434240004148) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 124809469362224) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 7969822190140798730272) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017686156) (lf 119853479051271) (lf 120957017686156) (lf 120957017686156)) (node (lf 68723570810925) (lf 8265123241897275113548) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 999881590043754508) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 990906278371524646) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 8855247897879028072492) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 1022413881831981068) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 8560181040999756775438) (lf 909411) (lf 909411))) (node (node (lf 42334217674763) (lf 94567060504620) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781505959783715651726) (lf 918829988206706734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716473473078755344) (lf 124809469181978) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057660081) (lf 999900282412793878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 1035930177802911802) (lf 2214797335) (lf 2214797335)) (node (lf 1098977826827436180) (lf 1035926878395613236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 124809065988156) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 990910676015448096) (lf 2072701) (lf 2072701))) (node (node (lf 6509830169) (lf 123152013983749) (lf 6509830169) (lf 6509830169)) (node (lf 12819243169) (lf 9298194953222417596492) (lf 12819243169) (lf 12819243169)) (node (lf 15101305049) (lf 8560081960708442816524) (lf 15101305049) (lf 15101305049)) (node (lf 3457327) (lf 7674728336952530599984) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 8486421102795223040044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386436) (lf 1022408384407977998) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859787) (lf 7231862348601457147924) (lf 1859787) (lf 1859787))) (node (node (lf 783705509597364358) (lf 837765197262700590) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686383) (lf 8855446057362144362542) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 138003474546720) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 7010483408616565243930) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 112156897542151) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 8486466146488078221370) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 1022435875822960708) (lf 123159866572952) (lf 123159866572952)) (node (lf 2072801) (lf 990893084097576996) (lf 2072801) (lf 2072801))) (node (node (lf 1351717) (lf 126452763508836) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 1135024762163855446) (lf 6778626117) (lf 6778626117)) (node (lf 1859747) (lf 5903633721598635327502) (lf 1859747) (lf 1859747)) (node (lf 3440955) (lf 7969885253729721565240) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 130304007577741) (lf 8855446056262632734764) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1022418280415428628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 120956211658772) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 918833285130780677) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 8264979113515059462196) (lf 12148170915) (lf 12148170915)) (node (lf 5973368901) (lf 1022413883576811558) (lf 5973368901) (lf 5973368901)) (node (lf 2007157) (lf 7010501426313609642016) (lf 2007157) (lf 2007157))) (node (node (lf 981886983751221386) (lf 117656804687958) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064487979) (lf 1080966172667314234) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 138003475005528) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 990906278237306916) (lf 3178765) (lf 3178765))) (node (node (lf 56628003282983) (lf 126452763656294) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430036163) (lf 1035947769116541018) (lf 14430036163) (lf 14430036163)) (node (lf 8781695141208057757862) (lf 990876589946519566) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440973) (lf 14899970108) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 122060556337232) (lf 548875)) (node (lf 7046766629) (lf 8043564137036567134252) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 138546787582052) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 999895883829346318) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5033385995) (lf 783720902222528556) (lf 5033385995) (lf 5033385995)) (node (lf 105015240155303) (lf 9297969756748374245422) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074081079438) (lf 124809469149206) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 7969714098252183502870) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 1135006071070359604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 8855419039062914973748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1022421581366280248) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 120957016965152) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780943) (lf 1035947767908483079) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 981896877006602316) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 8560009903114404757516) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178789) (lf 7969822198936891752496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 7896044227642150830124) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 8560262105793049591822) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 1035922481355735084) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 8043744282121173909550) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 1022408385615937568) (lf 15101206733) (lf 15101206733)) (node (lf 16174948529) (lf 999903580947726358) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825410069) (lf 1080966174076698682) (lf 3825410069) (lf 3825410069)) (node (lf 12819308695) (lf 1135006070466347060) (lf 12819308695) (lf 12819308695)) (node (lf 6510288921) (lf 127558583386172) (lf 6510288921) (lf 6510288921)) (node (lf 208915598770236) (lf 1044956070567280672) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 15100813465) (lf 1035951068523839584) (lf 15100813465) (lf 15100813465)) (node (lf 1515697) (lf 8265123247394833252438) (lf 1515697) (lf 1515697)) (node (lf 15101304993) (lf 999903580276637708) (lf 15101304993) (lf 15101304993)) (node (lf 3260721) (lf 990906279042613296) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 1022425976594284558) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1663147) (lf 8560027921910960783380) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 981880382318559239) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 1080959575597547566) (lf 132503030833297) (lf 132503030833297)) (node (lf 712787) (lf 1022408385884373028) (lf 712787) (lf 712787)) (node (lf 2007219) (lf 999887088541499418) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 1035940071326973959) (lf 1269787) (lf 1269787)) (node (lf 1405189058262892584) (lf 8265123232001670463546) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 190221619118106) (lf 1022431477910601798) (lf 190221619118106) (lf 190221619118106)) (node (lf 3195139) (lf 936838887815741476) (lf 3195139) (lf 3195139))) (node (node (lf 55528894341157) (lf 131950455947364) (lf 55528894341157) (lf 55528894341157)) (node (lf 109964384813188) (lf 1080981566367072342) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678058756990325784612) (lf 675618013457858574) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244349) (lf 8560262128882793775160) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 1080958476085919788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1022424877485293588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 999917874464882708) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 963869282075574277) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466515) (lf 9297996781644673400884) (lf 1466515) (lf 1466515)) (node (lf 1531272257321074708) (lf 1022425978204897318) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8121131061) (lf 8560036935707285307424) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094669) (lf 1080981567373705302) (lf 10403094669) (lf 10403094669)) (node (lf 11584834534455803985946) (lf 1035930176930496570) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 139103053766861) (lf 15235530972) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326221) (lf 122060555976740) (lf 3326221) (lf 3326221))) (node (node (lf 10847144907794660253702) (lf 1135033558256893959) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466154191170060422) (lf 1135026961187274842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 6789122473134578204686) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244369) (lf 999913479236878398) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1044956074325377112) (lf 1138821)) (node (lf 11342766245) (lf 783720901215895596) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1135039055815180400) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110232232) (lf 999900281875922958) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624254603) (lf 837764097616855084) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904807) (lf 837765194913890350) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 1022407285701640218) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 7010501420816051503126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 918836583665713159) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8855446060660679245876) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1022435875017654328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 990896382364074016) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228079639) (lf 119854821228549) (lf 4228079639) (lf 4228079639)) (node (lf 516143) (lf 1008918474770874444) (lf 516143) (lf 516143)) (node (lf 15101321437) (lf 7305649320498383061004) (lf 15101321437) (lf 15101321437)) (node (lf 3309861) (lf 972874282441343024) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3309929) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 8486340038001930223660) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 124809469067276) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 999881590580625428) (lf 1941731) (lf 1941731))) (node (node (lf 13758505101) (lf 94566926450732) (lf 13758505101) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 9298122879135705120814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948553) (lf 124805307662368) (lf 16174948553) (lf 16174948553)) (node (lf 958515) (lf 990906277297782806) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 1135009369000722437) (lf 5973155865) (lf 5973155865)) (node (lf 12819161239) (lf 918836585276473402) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769369) (lf 972881979761164350) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980484317) (lf 792723698397610020) (lf 16980484317) (lf 16980484317))) (node (node (lf 2617548835) (lf 1080987063388209159) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9298140915524447191126) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 7969885229540465754124) (lf 15101206689) (lf 15101206689)) (node (lf 3522869) (lf 999917876343930928) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204807) (lf 3252619) (lf 204807) (lf 204807)) (node (lf 90673421184014633310388236) (lf 9298122878036193493036) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301381) (lf 124809469083662) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389533805) (lf 7231916391796985692180) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 1080959577006932014) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1035923579860729902) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1022421580024102948) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 972862187813437466) (lf 2023603) (lf 2023603))) (node (node (lf 6107127819) (lf 1080976068271767559) (lf 6107127819) (lf 6107127819)) (node (lf 12416622761) (lf 981886981401952314) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350219) (lf 1044959921408114758) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 7969849213937586257956) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 138546787418117) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 8855446081551400173658) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 990874390923231246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 120959030247484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 1035922480349102124) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 124809469132820) (lf 14966988999) (lf 14966988999)) (node (lf 7584211047) (lf 6789095455934860443670) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 98964972798004) (lf 3422773267) (lf 3422773267)) (node (lf 33538930286643) (lf 8486421107193269551156) (lf 33538930286643) (lf 33538930286643)) (node (lf 1531287650886516756) (lf 1044959919260631078) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 958565) (lf 7231916398394055458848) (lf 958565) (lf 958565))) (node (node (lf 14832378005) (lf 117656804851798) (lf 14832378005) (lf 14832378005)) (node (lf 1126004372998078634) (lf 1135009369001230394) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980386013) (lf 5903597691702104670220) (lf 16980386013) (lf 16980386013)) (node (lf 3227925) (lf 8560081975002093977638) (lf 3227925) (lf 3227925))) (node (node (lf 11745419427) (lf 131949449314311) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 1135030259721994336) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 7674566188674247294990) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391829) (lf 1044956072580546622) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 990910678431367236) (lf 548869)) (node (lf 1384489) (lf 1135039056553410672) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 9298240000213807661152) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 7010501416418004992014) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 6862999539014284247086) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939847) (lf 1022407285433204758) (lf 14966939847) (lf 14966939847)) (node (lf 909359) (lf 999883789738131478) (lf 909359) (lf 909359))) (node (node (lf 10403111059) (lf 1080962875541815348) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 8486466143189543338036) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788950) (lf 1022431476434206768) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 8560081971703559094304) (lf 2023543) (lf 2023543))) (node (node (lf 120957017735316) (lf 1008926172358901850) (lf 120957017735316) (lf 120957017735316)) (node (lf 33539064504365) (lf 8855401037858544992332) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321431) (lf 999880490532110348) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 999903582021468198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 8264952087519248678956) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022405085738827788) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 7305793436785970806798) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 981879285692973100) (lf 13624369291) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 7896125293534955274286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078755400) (lf 1022431474957811738) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057856689) (lf 990888685111476246) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963853893275631750) (lf 981886979388424199) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098979476296319140) (lf 98964100382772) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 124807723647036) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 990906277968871456) (lf 2072827) (lf 2072827))) (node (node (lf 1288063580436086798) (lf 1135026961791287386) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 12819308721) (lf 1135019264605716556) (lf 12819308721) (lf 12819308721)) (node (lf 15101321425) (lf 7969786150348663422988) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 990896383437815856) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 8043699245025388494892) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 1022401787338113038) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056431) (lf 6493992585651732906004) (lf 2056431) (lf 2056431))) (node (node (lf 3154239499) (lf 810743599364210734) (lf 3154239499) (lf 3154239499)) (node (lf 132503030849709) (lf 981880384332185646) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 972865487086747680) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 1044956069896192022) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 981896878013235276) (lf 10805780629) (lf 10805780629)) (node (lf 1107986675349635222) (lf 8043744288718243676218) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123159866687640) (lf 1044959920871243838) (lf 123159866687640) (lf 123159866687640)) (node (lf 25636487230) (lf 828752495416639524) (lf 25636487230) (lf 25636487230))) (node (node (lf 11476983971) (lf 1135030259721961479) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1035945568885309526) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1044956069225103372) (lf 811043) (lf 811043)) (node (lf 3309881) (lf 990896383974686776) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598033) (lf 3473785) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 981879284820557868) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1022407285298987028) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 990893083023835156) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 1135002772535476270) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 7527109350565335220276) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 124809335046180) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 122060555894810) (lf 1859763) (lf 1859763))) (node (node (lf 14698111115) (lf 1135019265344110668) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 1008908579166224442) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 138003609157712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 999906880422182948) (lf 3260681) (lf 3260681))) (node (node (lf 810742502000967812) (lf 1080990363332509798) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430052551) (lf 119854821310554) (lf 14430052551) (lf 14430052551)) (node (lf 135805189808295) (lf 7010456380421731205134) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 120960775290940) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 990906280519008326) (lf 548871)) (node (lf 7046766631) (lf 138547525812344) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1135033558256894052) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 7010555459613533536270) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 126452897726469) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 810743597149618222) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040648847) (lf 1022431474689376278) (lf 16040648847) (lf 16040648847)) (node (lf 1958119) (lf 7010483406417541988374) (lf 1958119) (lf 1958119))) (node (node (lf 14161240211) (lf 98964099989511) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 8265123228703135580212) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 138003608895536) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 999900283083882528) (lf 974951) (lf 974951))) (node (node (lf 2214813719) (lf 119855827943514) (lf 2214813719) (lf 2214813719)) (node (lf 1423171021246464044) (lf 981896875664425036) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 7969687071156861091852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 8560262118987189125158) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 810742498980167724) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 1022418279878557708) (lf 1679563) (lf 1679563)) (node (lf 909387) (lf 990906276760911886) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 1035922479140667397) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 8855355985369596788782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078722576) (lf 138003608715290) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175145169) (lf 855766396733718550) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825410071) (lf 1035930175722176519) (lf 3825410071) (lf 3825410071)) (node (lf 1098979476296204436) (lf 9298194940028278063156) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348761) (lf 15235514428) (lf 53332287348761) (lf 53332287348761)) (node (lf 208915598835820) (lf 999917875270189088) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 6509830161) (lf 123154228609120) (lf 6509830161) (lf 6509830161)) (node (lf 1564849) (lf 1080976068808933452) (lf 1564849) (lf 1564849)) (node (lf 123709890961569) (lf 972854491232043020) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178801) (lf 990899681972748336) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 1022413881966198798) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859755) (lf 7674584206371291693076) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 918829990421299246) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 1008901982096457774) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 124809469231136) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056437) (lf 7305631313796454940698) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 112159246549068) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 8855401027962940342330) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 124809335308356) (lf 1794139) (lf 1794139)) (node (lf 1974497) (lf 8560118002699601379364) (lf 1974497) (lf 1974497))) (node (node (lf 55528357404707) (lf 126450683117575) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926681079912863791333380) (lf 8855473100950141190230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 6124994650483552600078) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 8560226100085774745656) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 1008900882584829996) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 124804502355988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517101) (lf 1044916484390223892) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 918833288956182580) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 837768493448773684) (lf 12148170899) (lf 12148170899)) (node (lf 5570600981) (lf 1022418281623388198) (lf 5570600981) (lf 5570600981)) (node (lf 8389599349) (lf 6494001599448057430048) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797013) (lf 1035945570965700694) (lf 10805797013) (lf 10805797013)) (node (lf 33539064487963) (lf 102262635266106) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890977997) (lf 124809469689944) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195149) (lf 999913477492047908) (lf 3195149) (lf 3195149))) (node (node (lf 56628003266595) (lf 126452897874022) (lf 56628003266595) (lf 56628003266595)) (node (lf 15503777987) (lf 9298194960918998990938) (lf 15503777987) (lf 15503777987)) (node (lf 9076843046387410583718) (lf 999883789201260558) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 999906882167013438) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 1044956073788506192) (lf 286739)) (node (lf 3825606697) (lf 8264925065921484406828) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1080990362460094566) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 7305739393590442262542) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 810742494416699397) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 7896044228741662457902) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 138003608682518) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129454063665) (lf 990879889018322966) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147925139) (lf 1135006070465789959) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 981883682867068980) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 1022424879901212728) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 122056528592928) (lf 2023655) (lf 2023655))) (node (node (lf 4228128791) (lf 1035947770123173978) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 9298140910026889052236) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 738667308729532428) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195173) (lf 990893084902883376) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3457383) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 8043618180232095678508) (lf 3959791659) (lf 3959791659)) (node (lf 1663171) (lf 1022431474018287628) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 122060555796494) (lf 614443) (lf 614443))) (node (node (lf 11610988683) (lf 1080958477495304236) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688745) (lf 8265105211006091182126) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948557) (lf 1022413883174158368) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 999906879482658838) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 1080966172666970119) (lf 5972893717) (lf 5972893717)) (node (lf 12416508055) (lf 7896125300132025040954) (lf 12416508055) (lf 12416508055)) (node (lf 8120901705) (lf 1022424880303865918) (lf 8120901705) (lf 8120901705)) (node (lf 1711436585663037500) (lf 1044957170078908448) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1319057) (lf 1035951066443415559) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 981902373222563926) (lf 1515681) (lf 1515681)) (node (lf 15101272273) (lf 7305793435686459179020) (lf 15101272273) (lf 15101272273)) (node (lf 3309873) (lf 999913478297354288) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 963864884968865836) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1022431474152505358) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 990883187419037716) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 1008901983103090734) (lf 5435957263) (lf 5435957263)) (node (lf 16174686377) (lf 95665565499438) (lf 16174686377) (lf 16174686377)) (node (lf 745555) (lf 1022413883442593828) (lf 745555) (lf 745555)) (node (lf 2056439) (lf 7969786158045244817434) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 1035940073541779532) (lf 3959644179) (lf 3959644179)) (node (lf 1405189058262794264) (lf 981886980059775034) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1558295504352788506) (lf 1022435875957178438) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 972867685371576356) (lf 3227907) (lf 3227907))) (node (node (lf 88253503491431971867082756) (lf 8926462052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112163408068740) (lf 9298239994716249522262) (lf 112163408068740) (lf 112163408068740)) (node (lf 107598678076771388835266596) (lf 7010438366023221690382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277117) (lf 122060556140600) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907596) (lf 94566053871660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 1022431474555158548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484269) (lf 122060555845652) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 981883683739484212) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 7896125296833490157620) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650886631444) (lf 1022431475763118118) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 8389566565) (lf 6789194540624220913696) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832328853) (lf 117655797940229) (lf 14832328853) (lf 14832328853)) (node (lf 11584825526706189451290) (lf 9298194943326812946490) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853197) (lf 16846143708) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 1044956070835716132) (lf 3244303) (lf 3244303))) (node (node (lf 11342766243) (lf 1135033558995271782) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 1035951066443448416) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 720654009731645454) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260753) (lf 990910678028714046) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1044957173837004888) (lf 1204357)) (node (lf 11879653543) (lf 9297942734051098345516) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1022395190134030348) (lf 15638143177) (lf 15638143177)) (node (lf 128108541313192) (lf 855761998687207438) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403045515) (lf 837764092583575559) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 8486340039101441851438) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 1022408385213284378) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 999889287296352278) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838675991) (lf 918836587625283642) (lf 5838675991) (lf 5838675991)) (node (lf 134702591025317) (lf 1008905280631341108) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 124809335210040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 999903581618815008) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 119855693889626) (lf 4228079631) (lf 4228079631)) (node (lf 1564859) (lf 9298167931624653324364) (lf 1564859) (lf 1564859)) (node (lf 123710025212065) (lf 7674584201973245181964) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162407) (lf 120958090706992) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 8855274919476792344620) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 138003608600588) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 6789122476433113088020) (lf 2056429) (lf 2056429))) (node (node (lf 13758734477) (lf 1135001672419213317) (lf 13758734477) (lf 13758734477)) (node (lf 91882494582086001678942224) (lf 8265123225404600696878) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101206673) (lf 1022421579755667488) (lf 15101206673) (lf 15101206673)) (node (lf 974947) (lf 999913476552523798) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 1135009369605242938) (lf 10268893333) (lf 10268893333)) (node (lf 16577454247) (lf 8486421110491804434490) (lf 16577454247) (lf 16577454247)) (node (lf 103972048137830297584074776) (lf 1022435875420307518) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139548161054703836) (lf 7010555471708161441828) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3422855203) (lf 1080987064931844192) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 1008923970986836054) (lf 13356277955) (lf 13356277955)) (node (lf 8302034753247350751392) (lf 990906276626694156) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178809) (lf 122060556075056) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335879) (lf 3375481) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651596) (lf 8265123224305089069100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323589) (lf 138003608616974) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 990888684977258516) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 1080959575597105159) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 9298194936729743179822) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 1022424878559035428) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 999903581216161818) (lf 2056419) (lf 2056419))) (node (node (lf 6107389979) (lf 1080976069815566412) (lf 6107389979) (lf 6107389979)) (node (lf 12416622745) (lf 9298140900131284402234) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 1022435876628267088) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 999903581887250468) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 138547391594596) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687883331) (lf 1008926171352268890) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 999881590177972238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 122058541875260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 34637904994347) (lf 9298194935630231552044) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027382927) (lf 138003608666132) (lf 14027382927) (lf 14027382927)) (node (lf 925807) (lf 7010456384819777716246) (lf 925807) (lf 925807))) (node (node (lf 10134659219) (lf 98962757812231) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 8855355988668131672116) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1022418282294476848) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 7674638256163890004000) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832377997) (lf 1135024762163740677) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998078618) (lf 8043744298613848326220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353229) (lf 6493893502061884063756) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 7969822193439333613606) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427555) (lf 131950456012912) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 8855473106447699329120) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755017) (lf 7969714093854136991758) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 1044957172092174398) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 999917877686108228) (lf 90119)) (node (lf 2751782949) (lf 138546787581957) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1135030259722158176) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 7305649321597894688782) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 7527082325669036064814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 124804636573718) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 6493974572352735019030) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1080962874132037639) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 8855401024664405458996) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 1022435874480783408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 7305739403486046912544) (lf 991351) (lf 991351))) (node (node (lf 120957017735308) (lf 119853479051269) (lf 120957017735308) (lf 120957017735308)) (node (lf 68723570860085) (lf 963882478497087564) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070935) (lf 6051207673089068548108) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 7969876236634862157862) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 810742497637990444) (lf 15637749925) (lf 15637749925)) (node (lf 5167996939) (lf 1022407284762116108) (lf 5167996939) (lf 5167996939)) (node (lf 893003) (lf 8560172033800502018062) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 94566926286892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 8043699246124900122670) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632368042000) (lf 1022435873004388378) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177937) (lf 999895884366217238) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 102263507681338) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319124) (lf 1135006070466183220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288983) (lf 124808529051708) (lf 6510288983) (lf 6510288983)) (node (lf 2056411) (lf 999913477223612448) (lf 2056411) (lf 2056411))) (node (node (lf 1288063580033433614) (lf 1135026961187028999) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 12819308705) (lf 8855473095452583051340) (lf 12819308705) (lf 12819308705)) (node (lf 15101321377) (lf 990888684440387596) (lf 15101321377) (lf 15101321377)) (node (lf 3457325) (lf 999903582692556848) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 8265060173910305767468) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162629) (lf 1022405085873045518) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958091) (lf 738671706776043540) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 810743599498428462) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 9298140893534214635566) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 1022435873407041568) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 1044957169407819798) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1008918475777507404) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287171734) (lf 8265105217603160948794) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311374549144) (lf 1022425980218163268) (lf 119311374549144) (lf 119311374549144)) (node (lf 210014640652350) (lf 7010591500505180471332) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013887651) (lf 1135030260460388448) (lf 12013887651) (lf 12013887651)) (node (lf 6778560579) (lf 1080981565830103126) (lf 6778560579) (lf 6778560579)) (node (lf 1892579) (lf 990873291411587086) (lf 1892579) (lf 1892579)) (node (lf 3359035) (lf 7969876246530466807864) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335897) (lf 3506553) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 9298140892434703007788) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1022408384810631188) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 855765297222090772) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 1135002772669693998) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 7896044232040197341236) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 124809469263908) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1044957169676255258) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 981902375571374166) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1044959922079203408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 8560172045895129923620) (lf 3293449) (lf 3293449))) (node (node (lf 810742502202318980) (lf 1080990363466727526) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15503794375) (lf 1135026961187111002) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394310) (lf 7305604285601620901902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 122060286918716) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 8560226107782356140102) (lf 155659)) (node (lf 3288670245) (lf 6862972516317008347180) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 131949449314404) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 7674638246268285353998) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812045835) (lf 138547525812229) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 8855247898978539700270) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978771065159878) (lf 1022435872735952918) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 7305631311597431685142) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 98965107179572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 981883681524891700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 1044959919931719728) (lf 135804653084887) (lf 135804653084887)) (node (lf 974935) (lf 8560118000500578123808) (lf 974935) (lf 974935))) (node (node (lf 2214813711) (lf 1035947767908483077) (lf 2214813711) (lf 2214813711)) (node (lf 1423205656064114732) (lf 8486484170782192386124) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 193520556769360) (lf 6493974566855176880140) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244321) (lf 828759092486406192) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 9297969755648862617644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 124803965485068) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 990910674807488526) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 1035922481221517356) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 918829989548884014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 1044959918455324698) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145137) (lf 122055857504278) (lf 16175145137) (lf 16175145137))) (node (node (lf 5972893719) (lf 1035930177937129530) (lf 5972893719) (lf 5972893719)) (node (lf 12416606359) (lf 1080962874669400116) (lf 12416606359) (lf 12416606359)) (node (lf 6510288969) (lf 15235530812) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 8560262115688654241824) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1297089471455625232) (lf 123152013983751) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564833) (lf 9298239989218691383372) (lf 1564833) (lf 1564833)) (node (lf 15101305041) (lf 122055186415628) (lf 15101305041) (lf 15101305041)) (node (lf 3211569) (lf 8560172052492199690288) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 918828890037256236) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 124804099702798) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 990882087907393556) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 963865986829303854) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 9298167915131978907694) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609772716176) (lf 138003608764448) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 7674566195271317061658) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 1035940071326973957) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 963872582892437562) (lf 66524279119897) (lf 66524279119897)) (node (lf 190221619183690) (lf 124809469526084) (lf 190221619183690) (lf 190221619183690)) (node (lf 16913400032) (lf 855774093315112996) (lf 16913400032) (lf 16913400032))) (node (node (lf 29140078370853) (lf 131950321729636) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342723) (lf 1035945570093285462) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280644) (lf 6493929531958414721038) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 990910677626060856) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 9298167914032467279916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 855765299705135124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 999903580813508628) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027071633) (lf 918833285130780679) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 8855274923874838855732) (lf 1532083) (lf 1532083)) (node (lf 5973254165) (lf 124805710315558) (lf 5973254165) (lf 5973254165)) (node (lf 8121131109) (lf 747685503100567584) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797005) (lf 1035945571099918422) (lf 10805797005) (lf 10805797005)) (node (lf 11584834534455804051498) (lf 1135009369001066554) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 139103322218715) (lf 138003609223256) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244301) (lf 990910676283883556) (lf 3244301) (lf 3244301))) (node (node (lf 10846892702916925472774) (lf 1135033558256893957) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023044291) (lf 1080983765390327898) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 6125039686479826386958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 999907981678657598) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 1044957173300133968) (lf 548883)) (node (lf 7046832169) (lf 783720899873718316) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 9298240003512342544486) (lf 15638012101) (lf 15638012101)) (node (lf 131957033582792) (lf 7969822180245194080270) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10403029131) (lf 810742499852582956) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 8043618181331607306286) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065127054) (lf 1044959918186889238) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312605488510992464) (lf 999887088273063958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147957909) (lf 918836583665713157) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 9298140896832749518900) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 1022425979412856888) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 7674701306558673305632) (lf 2023639) (lf 2023639))) (node (node (lf 4228128783) (lf 1080983766262743130) (lf 4228128783) (lf 4228128783)) (node (lf 4228341807) (lf 1008918473428697164) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212121) (lf 7010501415318493364236) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227941) (lf 8560118009296671146032) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3211625) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 8264979109117012951084) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 1022435872064864268) (lf 1794251) (lf 1794251)) (node (lf 13355938164704931299370) (lf 1044956069359321102) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13758472331) (lf 1080958476085460999) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688721) (lf 8855401021365870575662) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432081) (lf 1130500274231050272) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 990900779739562006) (lf 974965) (lf 974965))) (node (node (lf 3825475609) (lf 102263507845178) (lf 3825475609) (lf 3825475609)) (node (lf 16577405079) (lf 8043699252721969889338) (lf 16577405079) (lf 16577405079)) (node (lf 8120901657) (lf 1022425979815510078) (lf 8120901657) (lf 8120901657)) (node (lf 1711436585663037500) (lf 7969741127546529169444) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1843361) (lf 1035951068658057312) (lf 1843361) (lf 1843361)) (node (lf 1450145) (lf 8855419057754612645974) (lf 1450145) (lf 1450145)) (node (lf 123709622460577) (lf 999906878811570188) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 8560226095687728234544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 57349) (lf 3506547) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 8855401020266358947884) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1022435872199081998) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 6789194534027151147028) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 95666437914670) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 1135002771931299886) (lf 16174686353) (lf 16174686353)) (node (lf 680003) (lf 1022418281489170468) (lf 680003) (lf 680003)) (node (lf 2023651) (lf 999895884634652698) (lf 2023651) (lf 2023651))) (node (node (lf 6107127827) (lf 1080976068271767557) (lf 6107127827) (lf 6107127827)) (node (lf 11511308765289616048152) (lf 8486484160886587736122) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558295504352788506) (lf 124809335324742) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293443) (lf 120957285400612) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 8053882887) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112163609419908) (lf 1135024762164019286) (lf 112163609419908) (lf 112163609419908)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455)) (node (lf 3309885) (lf 1044956072177893432) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 1062944631225090188) (lf 1135001672419672108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989003) (lf 1022435872601735188) (lf 14966989003) (lf 14966989003)) (node (lf 15906480301) (lf 1044956069761974292) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 981883680853491719) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8043699249423435006004) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063285182484) (lf 1022435873809694758) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1024117) (lf 792721499374354464) (lf 1024117) (lf 1024117))) (node (node (lf 14832328845) (lf 117656670634070) (lf 14832328845) (lf 14832328845)) (node (lf 11584834533905444192282) (lf 1080966173204283450) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16980353243) (lf 127558584336488) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 6789194543922755797030) (lf 3178773) (lf 3178773))) (node (node (lf 11745435815) (lf 131949449314309) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 1080987063388242016) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 7010483402019495477262) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342673) (lf 999917877283455038) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 127558248792168) (lf 1138823)) (node (lf 12416524455) (lf 7527082324569524437036) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 1022398488668962828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 120955809005582) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 8855274920576303972398) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750395921) (lf 124804905009178) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194321) (lf 7969741119849947774998) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838659603) (lf 963872580610506757) (lf 5838659603) (lf 5838659603)) (node (lf 134702591025301) (lf 9298167918430513791028) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 124809469427768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 7674728328156437577760) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 119854821228551) (lf 4228046863) (lf 4228046863)) (node (lf 12819325103) (lf 1035940071327170636) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179345) (lf 7969732107153134878732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211559) (lf 122057602334768) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 837764096744439852) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1044959917515800588) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 7969714097152671875092) (lf 1941707) (lf 1941707))) (node (node (lf 7527046280383705464964) (lf 1135001673023848492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 981880382990008366) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948497) (lf 1022424878290599968) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 990910675344359446) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 1135009369000722439) (lf 10805780631) (lf 10805780631)) (node (lf 855785096216887446) (lf 8855355991966666555450) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622509769) (lf 124809335259198) (lf 123709622509769) (lf 123709622509769)) (node (lf 25636552814) (lf 7969786163542802956324) (lf 25636552814) (lf 25636552814))) (node (node (lf 3422871587) (lf 123154228772960) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 8855446079352376918102) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 990910674673270796) (lf 827491) (lf 827491)) (node (lf 3211577) (lf 855785088431390776) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598023) (lf 3408249) (lf 598023) (lf 598023)) (node (lf 90673421238057828838834188) (lf 981879283478380588) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 1044959917650018318) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 7010591491709087449108) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 1080959577141149742) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 1080959576134516782) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 1022425978070679588) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 999913476820959258) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 112159112495180) (lf 12550627475) (lf 12550627475)) (node (lf 1515689) (lf 1008908577824047162) (lf 1515689) (lf 1515689)) (node (lf 122610245066907) (lf 124809335406672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 8560145024297365651492) (lf 3178761) (lf 3178761))) (node (node (lf 6641602578041397330052) (lf 138546787418119) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 9298167939321234718810) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563297027211302) (lf 8559964868217642598414) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 1044939574134423612) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 1080958476622889004) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040845521) (lf 1044959918052671508) (lf 16040845521) (lf 16040845521)) (node (lf 7584210991) (lf 7305604289999667413014) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 1035926877187244037) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 918833288083767348) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 96763667513392) (lf 48934106587207) (lf 48934106587207)) (node (lf 958517) (lf 7969786161343779700768) (lf 958517) (lf 958517))) (node (node (lf 14832279693) (lf 1135024762768031830) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998013082) (lf 8265105227498765598796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135030266232520908) (lf 7674485122781442850828) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293461) (lf 990893084231794726) (lf 3293461) (lf 3293461))) (node (node (lf 15503515811) (lf 1135039055815114757) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1035951067651424352) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 990879888481452046) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473749) (lf 7674737355146901635140) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p32722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d663ac8811205144be1cd8685225d44c625a8492a25f21fc3a25031885a11aa3aed12f162a0e6c34287290e8a21ec3ae886d226244cc59990d915fe40c4516823d0cee02f41bf8187075609d2899d131073a4192898c39b0d0a1d1443f8759102244bc58a9131166613542a784250afa2bfa898c39b0d0a44c2897c39b0d0a44bc59991318e8a21ec3ae886d205e1984592512f9216243c2bb90f38e52408c1c0902505ea0bdc87947658eca01b2811c7290ca6091c1249022a25b1e3c3e0c85b0f811f1640d87c4a257136c28251298bc21872893c67d0e7d44964208636a24719c4890c437220943c639486e705ea0bdc878856a90df1d6443750d9884a199c86c511f8eba21b4397511d8e52090c1cf837ea237090c32a5119884a40da88bc65b0cfa443e411910f20dd445625985bca22319dc8885113847a444605e8274a21f203c39f875d0d6e21b439650e990fa203a837c5530aa218b487441698e5205a421e906f0e5209240b48380a21b0fc430c50658e524192885c39d0e520bbc1be482390f621fc3ae875910da2044885475b8eb6208a858c06d21620d5a885c5530aa2189c35c872ca213149c282510786961cce15883b88a8b19a4399873e8a83150404385448a43059c58a451b8a421b6428d51058d121952881c439086a00ca880c72d21a243f287fc3f10e2617bc24c848f054203a406550fd8e1a1a043a045df8b82177a87dc5c70d1a0fc438985eea1bb10b486e47378dee1cda399d0d10e6543e62e385cb040520fe41f873e907b1d7441e8636902f1d6c40b50f78e521cf287ac871102143ce21e90f1887600ca877c433085e00ca1bdc39f06f543b639f9071a0e22042875c833110143a635f873ea1cf17242e58032a1c719cc59990e31649439642787eca1c71bd439750e190de21c442450dfa066211a86ec6772129436e21290d990fe1d64408887b0eba21b439690d78d72153a86ac67d0e81434e1cf8a90a1a342f443d50c985de4322419c8631065433e11982b3050d4336440873ea1731d1c85c8286a19718dc40a884f108143263248645073a0dea863c2d104e1431605e8276a187160c58e50c1901e21f43f450bf901e42f643e886c8f57213c3d550bb846e0e5c146874721731eac4278882a16f03f408c50b586aa42ce03690b18f861d964228764a15f0bcc374810906850cb6020821b0382078a191c3230da60cb2856c4df0ac9040608181010dd142ae174837aa1531c5c09250a785ce0d0a30cc7150c31429636d86e70a31428e01f8147011542860e081e0a13f0e243e4509d80a608e411d8202a137425432a872702d5426610e821b04e10a6e14d8379212f07141254485890a425c1f9847b077a11aa84bc40b081a11aa84ac729047a1952849c053043e022a848c21506a1423e2b08654a11b08e433b908b88621952844c86b0f5d421e02a8411011542161d483b31df1420e20d86ad0c3d1e5643587948003004c003800100da0f7c3af87e190d21f82840c4c101151cd63e387cd0eba1d6c43688170aa2154c35c86270e6941fe20d808aa0fb215443187caa0b31c9c2c19058a0f7134c2938502a0f31a4424c507790fa1f1a83ad05d0b1d41ce43e881ca0e31d6443f506f8dce15aa810d0210ad541b633a8274a09b16fc37e8665209941ae174832aa0d316fc33183cb09f60c2c2ea50678a4e163a832c37d06fe1b4c320873ca0c71c5c37450618e4a19cc218873d0da215a276cced91829417e0ae8376a0bb40cc40e505b8e4e137c2c39059886e158a82bc72709be161c21b856aa0ab1be4334838b0e5d410e177837a8f93410c3ae886d20921f243ac905390fe1d0c3a286b70c461cba824c3710d764122828c87f209f21c43e450438f8e21ec1b886c10e85409e16e836e9db31bc476c8b712086305c392839d05de0df4813816717d141360e985d49db31c1c1cc874310fe1d643e49043182e1c948268ed902a60dcc1b8823505ba29e459486750e02414439e4ed98e0e0e643a1887f0eb21f248218c17209e3b641b9823707422b62827c72513ca05745f48577209e1cf431f86730ad230245d384e507aa0f2c7f0504d8e0e0e643a1887f0eb2214c8218c170e4a41340a9836d02ba2fa42bb904f0e7a18fc2b48c0909a216fc364504f8e4a1b4421b8568a09b1c1c1cc874310fe1d643e4887b0eba209c8218c1720a2413c59482dd070a0ddc53c82310c5218cc11b867515b20b0c13a8271181202f40e5904d174d414643f8759102215f42bb8ba720762fa2827c7010e4a1cf432b86730cea30245d38a790b7e08d41bb82db06b20c940e5904d87961752825c1a90b2941261b986290e5d410e383904310da1d7443d873f0e861a141c9839915b22dc4121904785de4116394837aa0871bb439686611811410640788110eba1d64436887f207f1cb4311873ea07b057411b85510d8e0dda813c2ef073a409a81dc4250aa540e63a1887f0eb22044212866b20721b0c2a750278e52409c1bd50398d0a08cc3a0883f8c6e21fc438883ea06f13542a7503582ba0dca819c87d10f540c6334902f8dee1cb2816c86d20571d7443d873ea04f1ca41be8153204e40a626a8550a04f090c56c88110eb221fc342873f0e0e3052812c5690dce0e02811c5692043139427380328c33171c34782010bdd185e30b80890c31) (ReplayFast.packedGroup 6 0x21462e09198909f17048b5484d8ce245ea149c0530525211633f90ce906319dc8624829876a42122e7c5bf0b9d044e01b81128bb717042ed41d78072075a0eac03903a90f3601d83cc816300d405840ad806a02b2057c035015d02ce01a80b28243012409040c7808e031a0f8c04b03e107be02581ee83e7012c0f943e1809a0f821f1c04d07c50f7e02683de8bbb17042ee47fb90e21fea412c87110511d9e43e8766900b21f441847f590fa20123ccc8450f311ece42287b28fc721143fa47db908a1f8a3aac85b0ea91dee42d877a8f771f6c3dd47a98fb61ea2404c8251011200641288008fdf20943f74789904a1e22421c84f224920ee427884c9057218c43047b990c61ee23fec8630ff91f7e431882a8fb31f643ef47f78fb21fda3f3c7d90fcd206e40d883a8faf206c3eb47b590361ed23d0c81b0f411e6e40d879a8ea721ac3a947dd90d61f723e8c86b0fa11d4643487508f3b21a43ce46c990b21b223b4c8570d911d9e42886c88c6f210c31b406d8ed201b23b0c76700d91d7e3b0806c8eaf1d7c03640198eae00623aac75500311d4e3a98018a34f0f2c33186fb08a202a413b81cb0ba91f3e3e787db110e1d02408c39902ba0dc436383730c6a1b04317874110fe21c440885548ba316fc2e845d38b7e174a2eac5bf0ba9462e2e4918aa2df171c8b75189896a4622889c677222544e611c9138a153014485450b7807e42da856c727215942ae39490aaa143086c850429b81460a6a841c22d2105080e029820287e701541f941e1808207822b3c7270acd1596393856487071ca41c1456b8e4e15aa2b1c7270ac515a63938568a0c315cc83041c98b9607221e1c5c9078517be2e385ee824b014409240cb809e032a05fc03d017d046601f81188bdb171c2f645eb8b8e17aa2f4c5c70bd1179e2e385e683bf01040ef41e78082079a0f1c04103c5079602081e487a3010c1e843d580860f521e9c04307a50f5e02183d686fb1ca41be437f8e520dfa1c0c72907011cf6392873ca30f01048c351798ce245e289ac727226943e602990f8a06b0e240ae8735206946961cd87468ea31d4400c51a387f245a2050c0cb013e028432a51a180da044c3bc8760a33f193412482470dd2467627084e30065029e326864b014e439a8cdc18b030a025c05f51998d0217728cbc04f00a60aa28cac66503a609628c9c0550a351d1e341870d0e8d46462e5864d03c609ca8c7c5bf0b8230325e8c70d0e1e2f428c6c6850d022b728c5c40f082a0f0a8c4c689085a12528c3c0730046078a8c2c05100a60d22768ced11d2a06646ff5183a066209a8c0c23722ff0e5c34284d8a2fb04cc85a511f8dea198439747a7909e1e9a813c237204d42f60f482b1050d136639790bd09b13f667ef85cd1fb11f1e88f87c6a2f70b4413c506b807e01048355179807a0104162823904e545de26886e8a0fb41f43645175840e33ea8b2d16500d945ce0369165016545c61ce8342a2df1a1c2f450c1a182112a8b6c2ef068120b6427882ca2d71a042ed476390b61d8c0365169895a454e8a9806ca11320ac431887285270a4c101478190d21e02429c87110a61b223bcc86b0ef11db63b690890581459e1c38a36a2cb456c3b051638f1e06ba8b0c7c10f611336266808aa2bf1bf442ac86310aa1b22405c85b10154576386868109260f643a390eb0bb51fc63f8915b90d61db28acc389070e225a8abc0ef011545564c689890115454e3b1885b0fe50b4e169808a8f2f216c3cb515181d2022a8a7c1e9068945360a7808aa2970b5c16a808aa27f08d41c48372a2730b14871c68b0555436e096813b0a09430e81b86f720e7189c396455786e620d42ab487b86920d0408281410249210689a85690caa139c272823f047600ca41cc2f705ea43ba41ac7cf0fb62062407d073101d201e43188068fdb03c4045473b8fb61f3a290c84f106902ae2908af101562c5439d8b2f0ce219b45168b33071208d489f886d10fa1f1c1cc90348e7719f42908af10e760e643a2473b8a422bc432b887b10fa21b439d8aff0cee19cc8718a2d07122cca39dc883109e210433e80ab162a14845788657084a436c5998675164a28b42df82350c6d02ae0558675145a19b4597867d164a19cc57f873b0cae0f2c37d87ed0e962c7424e87e910fa21ec2908af10e7e1d1489b8397165644e454847e98b7e209c3f485d504ae114a3f6cb2515fe0f2c31f863d12163f841ea83d709ca104c2b18fe3093a430a055c63f0c7a2ccc89f80ab145a19c4597874f0cfa452c58484df0b0215c42b144d990f61f1c3a084d78d820dba055c52115e208d41c4913f10e6218c3fe8875109e1fb44168657121a242437b914d0c5a18ac33e8681165e19bc57f8b250796112c2e785d508a2036c2038213039a02ac30888391076216c40d87f30ece1d5c256806d0a6613c426b84d900314536436887d0f8e1484578914d0d820e641b7514d90f6148457883990e81452e436887d10f64526387873ea28f41dc43651458d320ac4153514389b615428a0c425227944fe32b872d0dea2c9289ec15d0aa544ee0b3911ca2731c3c8868b08a26f1c34340873ea26b192c3718568a1a710dc32a506f904641ba821c6910ca90dee394824305de0dea290c5210ebb2a4412187292086434c290c75d0a421d74899c153225e)) (q (ReplayFast.packedGroup 6 0x4cb61fe8762a6571c5434782010bd14ca631f865304e14c9e33a93258e021cf21a3c45508c6195219fc3470db60cfa991c13501ee14040905321885a11c2980c0e326014c7e08586e880d301a4032806b03aa1e6c3bf8771263b044c00780ac865f0cdc19786e8a6371e6c3b853198f2e4c5e3b780aca62b0ef41e85313837607c2988c08d018d4c3e37286d706894c3635e86c526171d04984d05106dd4c1e11181e2a60b08940f053038dee1cc200bc76500da1e143f38121002e0f7a8b4c4050b1a037c8b45301812a02fa97fc42d25fb15e490752fb90561c7a97cc6230e814bde39092f58ece2172979d0890b9d4bc606980d11df9392e06f80d51be112ae01b803b0072392a252c4a500ca12aa977c4051acd4bb66aa8cf70bb235c2309c7611036184a975cfb90b1a3eca974d19d0a394b9e38690fd21d6213a972c10f00654b8e11b8288a07b102c81e52e19056220296fc1bb03a94b7613381e0a5b731fc1868ce8a5b31ce496bc3d308d54b5637a9100a5a71d1482e85928a9b15342ae910aa5a30f6428352bb8e520bbc831529789a613d22a6c54d0b36162495d9296a59f1a340ff85eea57726644cb92baa59b1a3432a52cb842e4492964c6850e8137de0cc8df6a5771ca41778717073a1ce495d52c78dda1cc2962c6f7237d4b0e331927ca583109422852bf96362fdc0e98a6aa57b1c1c3a152bba33e411295cc20106911fc606d84af0fe202c2950c10502494a7e35f862d0a9d48263309278a2ef1c1c93c454d8a9a4a5c8bb859b24121622941c819102e1cec442929ea41315f4941857d1032205c39d8885226e1c5c9508b63167e2ddc5b88531084a1bc434683f124114a0e26a91192506154295bc385102145de2bd9176a1731a1485c52b385de0e7482251778a9a162495987250e720bbc1ce871706fa41140a9864d22ee1542959c54d0b121c9440b88850e724aca95ac68d0e260fc42f352b385de0e7438b9185208a46f48cf92b193f2236c38392a2a55f0fac24952ad83a61bf42e852ab82ba40a2954c87f209e417a953c2ef073a0df4952c15320514a8e1cd8742a543057494fc3990e8a1d0c31786c106ed4a761cd9298a5370e1c81352998d0a1d1294bc59b0e9d4a561c887d700314a4e1a58342a5231c2442a528f872a08dc82f512b831a44aa946c23904e94a2e158928983520ee2943c2390ca94a160ae8374a507057459f52818bea174293fc6610cd229ca93ec3cb0ba949ee8818654a4f31cb493bd0d10e851fee3fd887ea4eb13549015273896610b490dc68d243549c6318854ea4df0254019526d8cd21cb2935c52b0e412b663428ad8a4d30e7c92b52678a521412932d04120dd498e1748380a4c30ba41be525f90461d0a92ec6350aa5496e124837ea4b317c42f45257848642aa92ac6f90e61494e05e867724a308e41618274a49f1f4c3bd8112a49b1d9c436524b811202142a5510989a64422924c6ed2359491e3298274a48b18ac39f50bfa17e154a921c07f099d49061748326a47f3b040c98e30a3cb134c8f2523d8ef21d7a0b4c16921e20df291dc07f0a9548e637b91ad217e446291bc431241d48d60b3922aa46719d439e523189a613c2917c70f0a4e1d0c82e8590a45b08f4822522b886215d42b452298ffa20ac42a84f505fe1c82913c4070432454e8a984a8a44b205c4428742a4071c1c3769202a447198437a872ca44319cc2be873ca43f08f4855521d83b609c2906c4d52419468e21891a2a4370fc42475219832a1d0a90bc6f70e1e149c90ad2070b2148262f385f12411484e1e083d0a4230e7c8de520f8cee02f4238520d8dee480e86190410a9e21fc901520ba0a21d0a904c7070e3a217c42e886721ea40cc3ad85530e8606442c85207903e20744379033207d4816819854f240718b439f52018796198c37d84d309e21ffc3fc882d0fea173c28191ff8be20f642f351fd902e15428fdc167070147e6868872ea3ef1a3c2f351f582ce43ca8f9c80110ed47c60c68504a3df17bc2f391ed844218828f5c8770e5942a608290a8a3d343d42a751e78dee46b23ecc7d900d947962948502a3c71bbc2e751e18142124a8efc71d100a21728eec5f10e39476e1cc82dd0e824766429887ea3af0d2c1925173879645ca8eac09d0195474e437885ea3a3053c2a551cf845a186a8e6c6ef0bea1c7a8e5c23d070147263da8760a38f0e643e78810a38b1d843da82bea38717d4862c663218945ce8b99118a38321fc87a9118a37f19a439751bd848641128ddc21904162142861d0f510de430a8dcc3cb0a4e134c37d84f0a36f04843c08756a36b12cc216848e85930b24163808aa3670b741bb51b18b9e46be2788801105d46b6333872ca33310dc8cc456f886e15bc2b151ab8a62163a8d4c4250a9d468e2b68562a33315c42b1517b8456186a167c2cf059a022a8b9c4f10ffa204a8b5c6f10a621c72892c7610f6a0b0287fc6672201433e2c084df0ac543161e585cea17714ac38e5085846e0dda834c8070a05409606190248923191c248503d877a0fca81ac5f50e3940963a88756a04314a438e487d8d1a43fa43dc04d234521c601a917290831c9c42047e98cca1fa2435c395207921a637e906890c708d481a40a1809e0282430d18510f5216e393902090b31a1485d448580aa121242bc7292049) (ReplayFast.packedGroup 6 0x4fbc3bd87b306560c9c089826719de0ea40338061196a32cc65e827f05754fe633a86cf0e7a19340be83b704e91dc663386750d9e1cf4326824d0e561dc43eb93fd280609dc13a9307076e0be49fc540382ee05f464c53fd8ede1dec63386750d9e1cf439593fd02fa05fc65d8c6301f2500c65c9405861204cc089540399761dc43eb824d07520e3c1b48cbca7fb500c3b887d718ce30941da93fca8071dc43eb86750c9a02a413a83b327fb19d4326827504ee4c1c17c86cf0dca319c39e824d0e560c9c0bd93f9872232ea9fbc21906a14e0e2e3938307962eb45d4c5f317514e0e30085f507962e9a633d38318cd4fbe2e38b21164a17dc59153838dca171c36b85cb07660b0c16683ad2705493e9fb8d5107fe359a8bad3f922ea33a291ec30d25bd1abe357861698cf19d4367873d0afa17241ea857b0c9a503c2e3824d0e5609d41388177016a05fc6778c67230f1d2430b4c87827204c463b4c67a30e321c9f3924f18ce348c63f82252479493e0938139025604c463b8c610a9615049d884190a224fb2633d3ef249e31ac6398c6718d24ef4201804b01ba0be43b187d30721493e91e8089010a08942a58d1509de346a91ec5cb03c60be491e924f01f203dc640523d80a2439c07a924e99df1934a0786e30dca1b3c029832d21ce0c9c19a810e990f4fbc6998d011a22327c6368d25042e03749de813101f2100c17c81130efa1d94025804919de0cd464351878dca172c367834b064e078c8c3832d0112021410290e70a9603d491e8c6d1a4a13bc695523d826e0d2c9f7923d282a0c249fe940318d2012c20480dd224a1a4c9999404a82b0e443e987c10ef60d5c089871b18ed48f609b93ef1a1e354463f8cfb1ae2037418481130096100491e541381c6504604a80caa81f010401e8276a49f493c1c8540d8eca1c6c3e18356a817035ca04c08f01594c1e2e59306a80f05242a55405a7de171c30b813b27fa012ca028c7518fe31a420380e10d2a4492a02c30909de3492a01cd1b1a560c2463b540181a61d929efd3df16554ffe9ff8c6d060e31929ffc309061633629feccef0612319a999c5af26654fee693858d1a554fe6109820d19a54fde20384031a914fd606b80df18694fce3b1875f0ede4c763bc931ca7e311941ea4bcd979a2f242fb8bc6a7df00dc01d8c72a34300dc8d053ed8c86192c247431b86364ef29f5cd670b1a35c29f4c04b008e312a15ec69505794f9e9f38d0f041233ea9f3c217041a33aa4dac04b136a33ea9e2c40f278935b66668d630b1a35b29f2cc770b1a31d29f1c14f081e152a5e6c5c7178a2f3c3008bcca68719649a153e198e213bc69a53df8be62cba9eecb230bea2ca29dec5cb27794f6e68e871b1ad12ff69ed8bf50c022ff29edc5f50bee2fda3dbd0770f6d4f662e68cbe991701340248c8aa7af037489253d58dae1b8c28f847b0a394f4e20e861ca7a333249e7cd5f0b1a35a29e6c5cb2797089c0f151b18cc60f2c8d853c9997e13bc66353c78b920f4a8c8c077010203b407891909037206c3b053c58b8e172428683f2857b0a0415e53c388b6104c1e853bb807e4eea9e0c41307a526ee20980ed08be133a4d9c5c700fa01ec30d89b29373335c2e68d149367171c4d989ad137217cc6bb49b58b8e26bc4da85f313754cce0769332a393472415d53bf865a0a9a9dec22503c535666ac8d6d0a02324a9ddc0ff012e439a9dcc16502c200ca9dbc67d0e0e1d02894c41122514ed631c8641055544a6110912893af1c6c2e689d6a7670ef41e953b18286144c2078546a75f10dc24a53ad827a42da9d5c1c103bd4ea6177871506854d7637c86f515193e7e17a824720893d6633b82769b5f1bbc9ae44c39b5e3d641298f9e879f19bc26183cf08dd4e9e35983b8a74b059c2ba90f2a69714c4383934b0b214e8e07291d4a74310c42b68566a1e31b9c878539f8ca6091c124885aa73b136c2aa502ba05621729cdc4310ac54e6633085f523ad4e5e42e8720a72b47e439f4df5833e37d29c9c13f02494e4637385590abe408c1c1538f8e5a474c38e538d8bb61c741ec85250a314e2e24d848e900b201443650f18ad610f4878538987e21c4c28c51638ec6458a9c3c6010e394e16440882b0e3942b62c090aca707080c1a053818b02468a9bfc0d9057602b48ad87aea6fb1d04317836ea6f71c7c415884aa6f31c6c2785377a5c21d029bac82d10294dce3f7882ea6e30bfc3b3536f882e0f5a9b6c2e70dd14dae33e865d093a1a5a9b4c23506dd4d9e2f8936585621a629b1c7150dd14d0e33e87070c024d0c3a05361896640c28ebc883110220b441585d10e3e072c8eb46db8db60c929a8d351110520964128848a5f74bec440535f8c0217449ad871ea6bb18042e7535b904a217a9acd0330e814d5e1768115064d4d5613c827503b608fc01953538be6173a9a8c83b0d314d3e08d90a6a69b1be41c3872ea697417439f5349a1be1cfa9a3c15306ed4d1626f922aa687437c34b5341850a07ba083c109020e1ba299fc68f054d4cf699c875688eb11d431f846ca677044c1a887c50efd4ce63ce81ef266f09ec0654eb98c82194c23847878636046224bc7e70f0d124624884968f6b01340248eb8857b1d843da82bca66b03c4267533388c2133a91bc575246d4cc631c864708e14cbe298852714b1))) (q (q (ReplayFast.packedGroup 6 0xfbc01954f1843e080aa77c3ef0a314786324864d0ca6478299fc201267d4ae638a92b8a9a353442b14fc99f9e39942778fc8a9db11d4238804321dd13a601584e8a9d7135442951e9a292136c8f4887ea9d308b42088620a17b1a1c35a90bd22dd1b6e36586daa43b08ec90e54e7905a20ec2e882510d31539617381db29bd538e0a08124a9c3080438a932b068217c41a5871ea6cf1a3c15393670bd1537e12081fb0391537633086f50ba1536e2b88565a9ae4ee42b2856709ce536621e8032a9af139421d8562a9ab10c405e867708e542fe21290bf2445534e0ed81c8a9a31b8c32a508185d2472a263c4c72101507ea6886e70ac50ad6a6593b7056a0adc441941f0f56012c023828ca9a3159c2b186d109ca0c940ed93b8a83f4edc441882d1b5e220441594cb0c021c1ca67871d0276507c3e19090a99f1804a66d2fb276d532e33e8659276e18049a851458d1e4cac10085f1228953263458239058a19c4153832d04e152ee266886d0c5e52eaa63c2390ce219522abc15d0e8a1d0c317862d0d7e155a97fc4b325fd53162b891f4a9874154868929ca703137c9c0537ba6f61a6243cc38b04660acc82a91950f531ea443c44cda3f21d02265c4cb099953069a6914725354da616e838526d145762e0915c90fb171c43e40a58c9e0292001c3fb00050c5e0a38316800b01340024cef8c7633ba99dc13326754b6633992d8a2d304e48b4519f8e52467a3c2c13b0f0948c637b9230a8af0834a2b5363a1f24d8aa36c70728d94c36315930ca2e71bec8b9515780a2455aa41c35929050ab611482aca86704cca1940b181b202c2a1ec403287948f6103923ca39b1c248e654bf827a5112a20c59f28814b7e10392de879f10bc1e751918c7646426d7c6591b5d4f2631d93c88f0f051c3c352cf8e2a4b3a988c0cf26214b7611192dca5e303549784e4b81c2392a8ddc70d237549fe32d927e8adf160c2b748518e1a2142427c70d109d0a4e10e8292a823038ca0853b388164eca98fc415278d428602090a0814b4c7c052816a9c37064c70d549385da524aa5ed0ef1072057c1c0528d858a4a32a5dd07706dd52e608a832aa96f41c43a054b58c4618a498554b38e2a17baa58c41d0a954536114914ca95f1a3c2f554ad87a200ac05f54ab8446077aa54c22b0c41529e20280e10ead529620c8546a9471a448ea47858e360d5200bc0890106099c96e8029017d000e0268501002e0014001878502415286024812f0ec5527e3488492a93b19c435a549b81ce4752a4cc6490ca61262a4bc6390c9209c2a4ac7b30f2141fe115907e814702940518654a9270bac01954918d1210b43378654a91f199c212844aa2af04fc8ab548d8afa4c92a45d1cb212a52260b1815f21cd521e07380a0a90b14c439086bf09e14386870869aa9070b9c19242ad844a09ba152c2ad0c920a92a40c67f051151fe85587010c821cf2a3ec8870e8951ee177839d245951de09f9477024a139c2b1446da76611b2a3cc875105a17529a9c65926a54176893905d0b2951de09f9423254215a2871c2cb21c551d636c8342a8e70d6485354718da60d0aa37c65b269951b63769394a8d7145c092480d8eca203429e5469a2b65122a33c45f07a1519604d83f2a63f043498f5463811a518aa2bc28528ad518e06780aea8c3099432a545f80760ffc3b2545d881e022aa2dc04d22c5516621f80aea8af17640f95455811e512a2d1c40f029a14342d185428b5b1a8c31042798b5a05342a5426f84de190413c44978242125c1f154538e2a18729b1c02d04060bcc9b1545187760f7aa27c14f083a151aa26c3bd08160f42a25c0db089202baa24c08f015d041e0838124a88f1e340d7544581fa0492996c04d2659510e00e802101150c7600d801f01150c5618e83150dd14c768ad931c877f0efc1e8431f845a187218bc119062e0c7c374409b8d1a17a204cc09901361952a20c419028614442a1543f882e0f4a9d5c21b275550f61dd85d907c150ee0a192a0a87310642da84cea86f1244216848f266250463489410890f121c246865485330a4414c8654a86b03b422a809b017d50ce07c830b022502c612980b0a86300c41f68202a85f050c2888124a85b1d84a15c7c506a150a63d081f0a84f0214044942587a600bc08c54238a2a04240925421886e15a23edc2030052032a0ebc2070376075a002c7db0eca00141ef507f81e241faa0fc03b08021d9284cd09905260d0aa0ecc350b1a30daa0dcd3d0b1a34e2a0cc09d21cd505e653858d19494f2632693c8a82b3464a01c58d1a354ffe9ff8cd71a220c3463553f981a231529e4c277260e09d28d0c6951985319e6318135198d1dc633a86cf0e7a1724126857d07aa319c3b893f9197e46840ba817f1932309404793fd015a330c0678c47090233328d0cc6727f232ec3b886750d9e1cf42bd857d18c64f248d082f9061a0c2465893bd19714f262e483d5197e1934126817704ea30949fe8cc30d664cd420c93c8a7fb112406d80b2a343319c9fc8c630cea1b3c39e857d0b920f5465f864d0b8e32640c080f9016a4ff466886170d5a1abc6618271196a0ffc677822701c232cc30e804b04121074663813523414ff69fc8181016a319c6318c9901f219d4367873d0afa17241ea8cbf19761b94126872b0e920e449c187d30faa) (ReplayFast.packedGroup 6 0x57d638b8bb305ce0d641a095f320ae05c40ba83b92a7e0b443a755f3a0b62ecaaf8c67104e94a4e26988071056499c94994f6ab5b0b2c3a74bb3ab5a0e74ad695f124ea15045d9852906f62af42c4839b1fed57c6af895ac8bbf1a042ef55f18e2e1bc493a95f0a317462c2a555f185de48b452e87070cd2411c1bd837d04622af4342839b099a1d041c58883161a1eac1ac834103d254fc143873382da1ccaaf7c35907721d3c16882cb14a62ad48bfc389046a19a48bf5073a1ea21bc8398552abd70b0c1dc55adabd656b2a5dc399070e0b74a5a94bb269957ae37892752bd557b63838399070e0b743a194b510fe21bc9a655eb97b21c1c1cc9208abd319a493c55e786f63e7c10155e582ce442a949c11b2525429638495550bee55340f485db0e3a0d2c1a083d90a4a4292af1c51d27c6148aaf0c70b0a52134c403882b0a0647fc81055dfa75a0602694c6f109a614a43858d2910a957762fb954d220e1a62aedc57529a957661c492c4a49b0b74926934cabaf2b3caeac23905864cfaae9c659108557461ca94c0ab9f087416c527fa4fe1cb2ae6c6cf21420c928e5c167239554ee178953aab9703a48ea55c9a6de0f5c20986b4ab8f15dc99349b38e4e461437485c90b9644d44d993b8ab8b194c2b455c382ce415aae0c72709be1c5cadd55bf808200fc19555bd8aee416aaddc70126d956e60a990569df30d2c1e586f10fbe1ff493e90c503961c6c191811109f53a8e8e087429c1b3be475181931c19549e43b91aca34f439441685bf0cc6549c8d350eda1da4462336c66d0cea29ac53495b7a76e460ca9c55b582ba4a0c2a855b3902e4462ad8c5730e7949c642a90f524e156be34484b50d69551e89b850316c20f6430c5359a09e551a8b7c71522dd419610d820298df4d644364a15942a2b2418bc1d30cca1752180c72520ca3e7c7e2815f03ca0c5c7248c6f1cce0c0442a537da75a0d0a986c32d04dd1b2698686c910aa1cec440937ca61b18cc98655ad96a649d45b354c78d16531aad5c4150a9556a63378043007a566aad3c0a302d556960b39060ab47059c9305571905640828a7c11b229d551eab88852a69f54648c444e79056201c294934e89cb10c42ba922b226a139427395470ca94d3e9a794f6ab4319bc25a9320a69f0d2c9a78504906b20d4814559f8de24de48e6559d9c423ac40c98f1aab3712d4ac8c42d08dd522e08d959085d30ba411e948b1062076ca5e559988260f5aacbc0a904dd565639692230cce2e5aac9cb6724462d7aac8c34b214d563e53985f514f1563623a847286bb0b9c08b835d064d4bd638592f520414a1e33a8771250d562e2689544ab1314c437895390c0246bc41686bf10ca1c72ac3d021160546be37883cb235e54e2407c80f223145ce26a9172898b131497e552989a654a2ac2c4d324cd560e2188470ab03059c1219262a5fb10c497e557f8246138c0875379a18a0f2c9bc52918b824a428cfc717233d5456238951508e555f632586e8aaf715c4aa455798d1a179aabbd4930dd1511608b9444aaeb169497e557389a654baab8c6330d8a0dbaab7c4370acd55b624d85bc8ed71d443b5556b839649f2ab4d5690b36169c78955699e2a16cc7f5536783fa4d9aab3c5cd0799060e01e803f03054f8634884949a7b4f8469e428b8096011c14555658e3a13ac6d755638be24caaab0c05300aa17ba9cfc67b273d557e2fb9020aabb054c2a8444f884a113aaadc18f0a9e18d4144555983820d12aabc1c10405555633d85f70e121772aa9c82d2a71554607c8112aa9f00dc01d84f8aa9b17dc384871eaa972a5495a8a9c8983169426094d707a554be2e0952ea9bf0bc4a6f5549886e160c2b35547848a09040195545822213d2795c4ef1e55550e33285ce9d7302f475c9110a6e74dcc960554189e220043b4553fa1420c8aa9ec4df0dd154ee1798032a0431bc481054d18d2210dc2c1856504825342a7bc6f129ed54ae378952aa1a71a448695539879636baa9bc201068153a699594e90c315236339948caa6b40442248dbea0431c2c81054fd810e02143104825904a1a5a3f7c65909aa1bc421283cb29fa36bc0a9882f0fde200422884f9015204440c455338c622152a98c52917a954be3888854a4b31eac41d82870d3207a492c53b1a7621242a96c1e906960d02a8fc579017a06cca8f552b8b821c24a75479b8f360062a69c2eb29a554a629484f4aa4f08c4421552581fe0462a91c8131032215439d863306ed203609a880c836706cc08b9506aa430574865c4252195547e33b864926623d64a0781dd098d534e11d94d288eb18fc329827688db11d4205846c89d313a40b5551d808200f4137551b82d603fc0c55519817602dc06555178842210a221c4430d35499e3859266aa2b13041e955138cba19645d2551189664c82a87c02f02d5543613781730645422e337908a81d703ac05f550b84460782865d0cb20753c360ed82769c37386c786550983ba0c8a70dce1b1d55541e2bc80bd031554162f481e910894e7e2fb8698a1e34e7c8788380aa07306ca80cc110bea305a233c6011831115e22b84670ca94d7e32c935ea9ff18e4323846aa9fb1bec32c860109aa0f2c21285cf26ea1552a7dc67f0d3153e60c580eb233542b62b890aca9ef1c2c2948720a9eb052408c54f380aa)) (q (ReplayFast.packedGroup 6 0x18ce319837702a650825c5c2dd0cfa1c1c83081530e7e21fc5ef904f07320ddc9b4823714d2494c5644b038aee1bc458c860116062be4a9c882d20b62194ac34b038aee2c643838673086241841cc94cf29964d0c1a582b109360ee40b7847089ef031c3a489b316360b745fb85bf0e0e1bc45358b990796198c58184f7177d2c0eade80c694d70b743a4906102a60e643a1887f209e4da41bb8a6b046e494c56549b38e9226cc58144f789a614a43b388270ff2217493e84f7061653da523c65f0cba291a2e2c8551026153a2e1d3b711061eac440867d0e0e215494885c30b8a1d443a9879f1716183430581f10ebe030c1464b8ba76e22044158883107619f438394cd0d321a5c38e834d294d2c365d98bdb17162c3416e8bd917862f7e30085bf0e0e1bc44418881105a20acab2885497172ecc5ed80c70e0e1bc4a4682e70e022e2c32e8bd90c02475c5e1c399276d2ece3a480c696070b9c1ac87012b8e0c9c1929445159f428419f4a37a0ee209a4d9c4df0e2e15dc17387011365271617383590681270e16e92908f97057494795230f9654cc2aa4631aa5a5532272c87f209e4da2170c68b0e4e19bc27240c78de228dc38380c7163e0b841c9839d07422d9c56782dd0d0a08dc3a18b03110221fc403904f06ee054c82b85411786134c294926723b606341d78cc489cf0b2c15242e185c228dc1cc839b16ce0dec56742e1946e1c1c0638b1f0e862204415834f110a1e2443f90f517662d9c17789c513861bc4af28bdf06f60df426a8acf02a6155431884290856215416f82e10eaa1d4c3c7878309ce13f429485410b123fda273c12109ce030c0d34bb3976628dc0638b1f05ba1c1c37885411786134c29486c91a760e1442a8a6f11021d0487e86852bae30025d9ca37018e2c7c16e87070de22c0c3a1887f209e4da45378bb3159e08dcadc8376976708e4161869120b6415c153817726192c0e5ef84d502ba4a0c3a185552a662202529d069110121f62fa90208f171354ada40c7946e1c1c0638b67073a579493490ab24c22b3c118815325461a141cd8883110a1eac3c48a52818f0be451b8707138a270c37880c707260e8456786850e8222043fe880710561e2c5e184d30a5253dc81092670a06436c10c83fd023e0d4499d87bd0f8613dc3f08765018650f442c478b818e0e4c51b83a1159e1e2c38386850e8221fc827888110561ff4441882d046e2fec82b815302ca0ddc36389c7086e416c2c3857510fa2e74acf8c008f1728dc38386850e8222143c4887f209e43d4440882b06b20b9c17c89c513862f7c26a815d251e155417282e3085210ac00c87510ea61f143c5878316062ecc5e194f727ee40825d9c4fd0e2e139c06195f296071bc429b8721026e04b40d044e7824206bc0d040c785f228dc38386f10732031c2738acf0d0a08dc3a0888311021eac3fe880710562c0c5e184d30a5253dc81092670432047c99d84f496070d641738717068207a414382b107721dd682d817120ad139e51b835905ce1c1c37894770e86220c44085211056538460087751786134c27395470d9605ec193477585ce1c5c1a095f917f5031e51b839905f21c1c4e289c317be13540ae87432506220c43f88850aaa1e9c3d5904f0f1218d4313862d085210ac408905f05ca0b8c3aa87750fa60e440638acf14a7294c38b8541178616242948ff694a70d6417394730682046c0f481a125160a1a063c35904f651dc0d481a10346046c063931128e6034c36d81cb04b528de949839d25262ecc529870707261bc41d08b0315322bac3428741110221fc3fe882b10de46b482a8b39146e15d4a6a83c52b2a15045a384d30a5253dc27b82ff061234a2581c7070de252ec54586850e82220443f87fd100e20ac43791ad2bb22be4512857529aa0f14aca8b0309a614a4a7b902124ce13dc10c811f267556562ba905a956b192413a4a53a5261c1c17c83930de2294c3a1888110fe1ff4403882b10de53dc81091ad2bf5294e5d992930e0e0be41c986f12bfa21fc43791ad074256545a38ab516fe576411b86850aea294c05e8bbd056a56845df559597664a4c38395fd10fe1bc426f886f0b0e5654affc575273557ceaf98858abfb0e4c3a155fb84321c2c29484d30de2499c28190db023e0ff41a8933b0f7a1efc27b87e10fba0eec1f085f5079957ce8a781a6abdf07ec1a055ad8dce54ec21d856aab271ff427a52f9a5f21cb2aa3c4d32b5a139a949cbb32bca57cc2a0870717661bc49498b0309a614a4ac9839907362bac54c9547235a415459c9253146d564e38386f11fea34ec93c87430aea199c440922915f14a4eaf9870725260e641cd8b471532134c29495472b254a4e38392772be62ecc37892932bde56b2949cbb30de24a4caf7c5752b29551e439886d100e40ccaa34b03968e52ec58155ad86b20b9c36586d90e2a1b6c1939445067e070410d8203086e15a40b69477ab5a0ee2949c2e72be61c1c5d986f128e61d0c21b888128ee4a4caf78b46869f1bc429b834f0e415366a6b94d90ac557e60f495f6abe72eccaf295f2abeb059421e856aabe72ecc38386f12bea57cc2ba8b390cce46b443690332bf20e6c54c910d226e2d82afcd1010e822d8434283f10c322a62afbc5f510a157d65d987070de20e64a5d95f520b615d457c866724f1) (ReplayFast.packedGroup 6 0x549aaa0c5f12a6753748449222a2cb4594a055529884a210a2abc3990aad548e37295ccaa2f1c94add55138806559a845c72721151e1610c8784aa130e84aea52c38df64b0a2efc70d0bbd541e337959aa50f1c9494350c58df643129e9c65b2a254ab633292ac90af15dc0b383810da64f4c42b533d80964cf29ccc6f52731475e37791d6a4531bcc91454d58102133aa5dc0810c4117ae14a85eaa96b06dc2bc80bd0cee541c0c380ff2b4d52c625a848ea94f063c97154818bee17d459154778ce64c92a22c81d23554e1e9c39222a6b717d44d9935b22d54e1e2fa9386a0e7160426f843720b64e242d4921a8ea31d44839523b810648ea9fbc3d707854f4e31f873ca79719ec34b5387a3a645aa9b3c0bd04dd44562c29114a13719c4344843709be161c82b95f502a605841bb90e70462426a9acc23706dd470e38991c2a4e7413c87a9272a6230b1435a530d8d12124a985c49d0cba1a6a97cc67d0d2d423639385c70d1e423297ac42d08e54a56903858ea4f7217c42e886f20664be2869c49b0b1d3be64158ef891831a2493d48bd886e15aa3cdc72721a51dae45e88c083af0acc422948103ae096c01a876b28c5075e01c879b03ad2306460929487c31f9c1f052bf8e4e10dc869856902c2439a949c685046e210a5c7d2b5171d3be62988ef90e414a2e9298a8ea4fb1bbc9c34bbf8e4a2efa939c5550c6a417a8e0d1c10e8149c611a8a1c902308b49e94557902241442ab52678e76221c3e6881709b61d0431685548553194c15451c387e2148a8a3c079022e53e2879c2390551433613082690ca942ce0b69509011541f6851818aa0e71a6434b94a70e3941c607f94f487d31854389868707d2179a834d2ff171940ee2df83cb2a8134ee2c292729a531614637c71d0d2e1494ab64c01816e10cc2384bfb82ce55ea5fbc67b2bb9213e2fb884e97eb15c482d4bdb90de41cc1b6873097b352d42664bbf8d224a1a5a3c2330566096a0c1c167030643cc5a38187003e01bc84080be968f059c0c1818521e600845a34853823202140f1462590a618943158c6f0e592ece30094e6973308ec9e54b978d0e57825c5d4f30bdd2d8e2bb91f496bf1bc4a944b538cb61cb25a3c07102312c6e03f82d896330b448894b0d87d60f0a581c54b0a3d2b2e0b395c506fd139627293b6959310c42b986330da2158a55ecbdf276d2aa60a194b0951709049b34a6b82a648aa52ec235071257648a3836e942b0bdc1be49b38de2470a429c85310aa21fc43992f8935f1c1c89349ab8cfa452247cc73f110249c443f48298de2134c97a47ef8e2a55e23dbc39b0e8119b69d9846a8c6719ccad8437585ba08d40e983750f6e0c4a2e1c39926d113de34383038e2a5782180c39906024da4315907c86030e649ac887f0e81056616e870702ab0e5c34282372615031e063870702aa056433e830309aa0c040ac84f7018e1c1c33e85c3073a51ec177921128fe1cfc30086590cfa220c17e883b144a2a2c15986988b8713dc181815502b2170c3f78b388b8713dc063870702aa056433e948d15d61cfc17ec6010cb21c1c37882fc89ef0c0c26a80c70e0e05540ac867d09ee0c062be90ed060113de063870702aa056433e8b5f135e26ac959839d28f60bbc90882310c8251fc5348ac90e7a2c6432f839b05661b2c9db90b9110622040f487ab107620ac1a082890d321a6c1a7882901aa182c30691628607031c0aa81590b8613dc5a98577060513deaf2947b05de484452e8abd07360acca6543038c022d4c1818b392a7220b482d886520422d1a181c6010cb219f438386f1291a2bac39f82fd910622045ef882d1056174417e871e86032ce488582ef2422054c55492a320e215420acc0c702aa18cc47c8159060215f42df86f106060f2c331866d2566442ca3d82ef242208c40a9903b21962054342882d14290c0e3a48b98860315f42df89b30da61c045758af92566442c90886630462054c545868521950566063870702aa18cc47c85bf09aa1bc43a4815916c62c6c959839d28f60bbc90886410c9a091c95f8acb0e7a0794342839b0d961b443a08f4f110213dc17d83030601291e34290ec93671d245b18b1b22160bbc1ac8175064d23e63a48bf68c67055406386332bca19b63a48b628c67031c3a48bda8b872f64af28b5e89ef2154866415582aa1e2c58641598e922fdc26a82e7291a1c041ac863317320c9c41783cb0222200427c41558e0e1bc427b839314d64edc4418881105a20ac52381550c02533ca65934317be36bc38e821501c20b7401d840102760d4447c90b282ab29ac27b8393276e031c2bb8a47074221fc82788811056220c33e87070de226bc4d58b1915920b745c5834f26d208dc5cb83770cba19b40a9815902aa1cf42e186d10d8626ca523c0c70aee220441587070de24c9c173948d0e024c941ac835d148e18ec9ab83252b82428409283450e2a2c0c30091d696072ef4aaf8bf494d713dc1c980c70e0e1bc41d0874915961a1411b85770e922fdc2df87411106220443f882d209e18cc58d82dd14d621541bb8b9909a2054c33189b3aa2e15a2319c74917ee0b9ca468701264a0d645cc86572ad60c9227bc0c70aee13dc4d98b0317160e6416e80c70e0e1bc49db888110fe2f7c8278b9726d219b439e86d10c662154269905b1779)))) (q (q (q (ReplayFast.packedGroup 6 0x1604063920d0a62001437586cb0d0a0e6c93d874122d6220c43f88850be21eac437875b23ce40bc93686290cae196c2c7849b217a2e84539923717c51606383858110da40cc951858110da40cc4c5870703ae4af41c983991536568c9068abe8b031b448cc85810e0e075c4c6920d16aa576452f498d83ae479c383920d20d116060eb91e70e0e1b4c2c091cb241a26244c68b8d05d319dc17445818dd6075c8f38707241a49b42c08a5e931700144c3c3590742189242fc411044e18823dbc65b205d189636986cb2a6d17fe26a872d10da43a42a845fd8d4a1952174d51f05d1160636986d117b500162c081d7290a18940028b690e0e1a141cb874110fe2214437875b23ce57645cf8a71246e4bf424d91ab018d00162c080050e9a031c34187090f6e14c438482f90dd6220c44088850a421ff4415875b22d61c842ff85fd056e4a245b042b7809a012c2ef40058e021d3c31294850b020adc42f81d70dd61b2c002839716d627140f4880490bf16043418709290a075c375885f10ba21bc8198741072e1cb432d8b6a856f1604341870907264ddc1c987010e9e1894a428581000b1a0c38481d705f21bac3a0887f10de479c0028b6b1742576497e8a72800b1a0c3848741110620ec290865b0bee5554aa6871d25ce1a6481081eb0a6a14dc15b9091000a1f0a312d4850b02075c38086cf0d9a18945aa8be1131a1c2434183970e8221fc43791e72bb22e3452f898721a61d3a4c3c6250b022f843418709290a2d541cb8741110a1d6c440882b0dd6262c4c382f90e9a031c29889de8c4b1bac0eb8581290a474c31254858d960d641ce910b138a579c4ed821d02da0ee2944c037007613ea5edd1cb246a2922312c4d516d21c1c34283970c4a2f6c3a051d38e1248328c2c6d12331434ea8f94b497b72f6c43f4b618b22163c09b80df28592d2636986d102ce0e04329856a9293474c8f34581a5120e8494490d3018e522c2c094850e0e075c92b8b6916aa43f4440887f10de479c59d938116921f2e26985290f951606a4292bd03ae21fc43795d923ce16045c6925314bd16060eb887f10de57648f386d30d9646145b093810b02252452494e529b52d862b88b60a9174a2486980c70da252141cc948b2333160c8cc548ba4d22d52a42c707241a075a944c6d103ae434c0638ad10e0e483489b8abf10fe21bc8f38b571555434e9448ad10e12075c9068abf0a62075c375913710fe2214437875b23ce49b45558a1721a648da944c58b0e021d3c0eb83a106b224a41659288a8031a2c9bac2cb0d694bee1cc8742a42b196c39691a390da40cc8934b738a2215024efc5910b1e45ac390813701be17f42ff942c900b196caaa88050e59276ea3d953e83af1c0460981d7018e1c1c5b98ad72546220441586eb0a621c8434282f926961c1c9518881105645ac10c88850eb614c44ed89df035606b41a887c30eca101c2c74b75835650b25b9c70118261c1c0eb80c70a621bac365837b16de0e643a18881110a20ac3ad878922d61c842f8834b265630342fb8c110d160b2c1d0947302364a242ca81a5093603049da86b48f971bac365880710561414a4587208ed752dc8a141d796e60e843808b7303ae0e745b741d78e02304c3838b7517ce2b5c951887f21ea220c3d587a7148e2e9434284d516e60e4c4ef82f90dd605748e382370f96155417182e50c4e10ac21492ff0ed6075c3a68c1096eb1c0460989dd13c253145b7857116e60e4c38389db13be0be436986cb0e86220c44087ab100e20ac1d0835915ae1a1411b905b1796134c29495850a0653dc810811b025a0ff410c834506a207a43e18287280221625b9c70116e62f9c2b895a316c22dbc2c083991ff12dce3808c130e9a304426a95b5135e2dbc43f926121ea55725b8d3b309252d860db86cb138a0d64a398a9d297e062c19182672a7d2d5e2c191a296971c1c97d89ae967b0d6454ec1b70771206e2fb85f31825184640d8610947728ec5b084c50e962dd217ec2fd135d28ee5b985310e0e28ec5b889af110220ac93e8b68947713143a48b74925f26bc24e9074925b44649ba92c2898b13045b084c516e624a637b85310e0e4852262c4c116c2561c59e86f7125a24a40d581ad098a126c49786930cde2dcc383920d16ae10c42ba923708d628ec1e2926d10e61ff44159485244e45aa497c4c112571cac3a744c589822d845b985310e0e55ac2c744c1898a566c5a5870f2b0e2cf49068b570ada567c2608a3a898b566c5a5870f2b0e2cf49068b5712561cfc43f886f0dee4e54962865b147613145b8492b8ada1c9c495892f0cfa1a145b88a9d0cde5342acfc6690dee1d345b98b710cfa26bc4418bb316d14bf62b684c1a5fa1304aed559bab0e2cf49c08b5724ea2dcaac3d1e710da43a4ac3911916ad561eac38bf51696561c8f3886d20661c3c893874d16e1561e8f388730ffa1bdc5b095871696134c29384f107962da2ac3cb6123ce21dc3ad886d206624ac49784370b0e415c94e8a9d07421a44ac3858f093612742478b7107d60b2c9dc81fb04820a9aac3c53116e547ae1689110a0df208c837925f0e8a205c35b862323d555e6082956d813a05aaab5d2070dda2dcaab3c7452acb430c43f456f89be15baaafc4150086013c073914caa8f10b425a846aa087090c8215527902e) (ReplayFast.packedGroup 6 0x2a442644f9a3860fc490d92cf0246440a26bcbb9256a2faa225c7450e8618bc26b41cd83a21c0437580050d26281c5058d3b0c222fcc2258bb109f22dec0e68ae31412283436786cd0d12524486e8249048e2a0c3df87e9096a10b4344866f000a1bac36786cd078a4ecc24994870d6a17c494e91832a851fa625a842d0d1219bc36986d12a0e11ac0bf81772a3215e424985890a2e0fac97247bf896a10b43449189091e54649d995068c231c0427c8b7b0c222f5c2c38b488c231c04002861117620f2c27c8b7b039a2b8c5048a0d0dd61c3c95188810ffa109ca628c068c231c0427c89df16f513e638081cd15c618445eb870f254613e43df8bf311021ff42ba81d1096a10c433787010dd61b4482c846b180e0f1421347bf8e020734571861117ae1c3c951875390fe43d495546118e020734571861117e6096e0ae825b25461b0441a928e8c23565427cc70117621c0436880050b7e34ec0e68ae30d0a198ca908bf32332301c37583cb253a220c440882d0ffa4b0c0e5842717ae416c82b817506b20c8a213c4d31f21108e26a83cb09f10d4e7ec8f4e839b1c043088b7b039a1e2c5f941cd8e021b3436781cd03a212d421694910cde1a2c5048a0d05c215d4ad0846b02e605bc9d98493053e29aa0e6c701000a34ec5d890690cc60f2c3088b7b03a21a2c5058a071412283434986eb0da21b3c366844b17e610dca638a83130e306438686810e8242cc441888110fe40cc2138423105a1ff482785d5218a072c10981cd29be1fa45eb84d32a5e0b943a987bf06a6054c2b58583180e3e4629384f086a70be41b9825106a60b2c1d083591f211fa621b90570b0e054c9dc837307d64e2c3f450b38cc616fc41e8843104e220c86287410be21c349958c18a0d31c04308839916f518463808d3b03a2001437590690c2256045f946119762282c50386930897109426a8663079616fc496911922e62054409882d21ca210c3fe90c508a2112c34084f90426101c06d81350c2141a612181d10d9e1b34a484d3b8e0234ec541823504662dec1bd8ae29a770744380906915c60b143388d3b17e618a4118800504e209d40e580a9211644445d8508b87964dcc96150698e0208dc5bd908102a607443388d3b17e6135431a862f0462001436786cd0aaa20548d39491176134ee3808d3b16f61b4c11891fa9a771c040e88231046e2b8c11a8a830d9e19c43cd49db8a4e2f5a0e8c1d108550c561cc8b4085d344dc51d929d130e2a820e8c3150cfa0744380918517e60ba45c991e710da40cc4ed874485d31c040e8918517e60c5433e80050cb21bac69d8bb90e1e1cfc9ca888310fe21bc0e8870117e600143d5899d134219f432c86eb0d960ba48348a652bb2539c5ad85f10be649a45f5868d2a0a2b1269dc1d1230a26744d0870117e60c5433e80050cb21bac8458745110621fc437911f05d22994a7385f31a762faa174c6cf0d9a0ba4869508b83a24614834c39307360e64562925716b5276e0e8929d07322b141bd8b5a8eb30f2c80443158eb20c544369033226e30540e88bef20e62f4c38790690e7d0c560e88bef13fa27e43808c1b23ce2eb4a628b772bb20c5453f475998061c0460d80050cc240bc4369033226e3b64439880703a22fbc3ac8bd30e1e485c90c91088eb31a3421b86d10d96161c1f8921b271210648f744c58cb20f2c2129119093a43020e8c1d108571c043a741d18e0241a426289db16f6074460c870d02ba0e643a0825b8eb221fa0e8c4c50e02276c5bd80051836196426a8a0b140e41a42df82f90dd6175c4c3853f15c62f5c1cb870f0e82220c440929310aa10a421582e305ca1d4c3aa879f0ede1f4c1cb874111061eac3d391c1046e19648e383910566211497181f128c6074412d49db86b21b2c1ce948528e6271429f89da898b1e2c845853f290a1314386920ca117422c846c70f241914fe34686d10d9616149c483f10a7e47ba845c3590d962d3c1ce9473138a276ea5f89daa0d31a0433e8685182a261c56f4bdb8cfa1d12535c6cf0d9a1b2c1ac89c507720c8c866953e93bf1b4491a432182a6442a18ac0bd0da21b3c36686cb2bb648ac91b832108260c541b289de83af17cc9e54005800a2f6c5f281d710da40ccaf28b6d073243f4605898715aa29ac84541d7800a57945b6835913aa27640eb86d120d1422e0028bdb17ca57945b6835913aa27640eb86d10d0a1d0443f886f20d3479caec8ba314ea0c849154a6b800a2f6c5f295e516da0e640eb86d10d821c34605898715aa08dc897904f10de0ddc8f38a6a97b700140eb8bdb15aa430c8974bdb800a135493495b516d929ae5358ba2931743a483b886a864315d405e92372bb6104c4c5818b0642045c4efc2cf04dd262e0d881b521652366345908a800b075c38380050b03196c8d1902e800b262c38381d70b02031c90685310dd623648f3926d000a2afc5558a17246e263624d9294800b075c2c080c711b240bc31186570dd600144c5898d0d0e1c1c29886eb0e7e481c2c78881093620ac8b585f126e9236637587070b02031c298887310561c848b587fd251221dc3ad898b05f2277c46c8b69843214c42c7840716c1277e3838581018e21cc415916b0be24cac002498d8e0e48345698be3131a21cc415956322d526368f3927f211a2e824c5c70703ae)) (q (ReplayFast.packedGroup 6 0xad61f5848e83a3073438380050cc21bac93c81d1039a06940c180c707260ba489b82b511010ba6a4284c083a3261c0e895e5039a001433081a50306031c38386eb244649e4439886d07260ba4819873f0d0a41cc54a41d1839a1c1c9068183018e0014911886d206626bc3a681a5158607445ac42b5905620cc0e680050da61b2cafb952d2399069615a81cd0e0e00141cc81a524ee447a0d2c525000a07343008183018e069438083730a7d14961cc81a5056a07340c180c70e0e001417c86eb0a4a220c41685e70cb2532ca6793430ba2083c07085032ad1179e2f383a1130e1d3430b8fde8bcf1c0429fc74d15c114960e68183018e26bc3a6860886e7073400286010e02261c3a69500834b0dac1cb8237056a073438386850e8221fc827837310de2204415880711061eac0c180c7000a1c0417c86eb034a063c0c6885925c6561410480dd223e140ca6791cd17aa14fc60b4503826e06bc8968350834b0ad40e68707072e1a143a0887f209e060c06381b7046e0dcc44287890da61b2c1ac850310b2453c0d245039e220664745833b1dde0a041d68ef686d707340c1874d018d0ad60e68183018e1d3400281cd056a14dc4ef81cd056a14dc3808183018e181c1cc86090e46220429f880717aa0474ac242b58e0200140e68183018e181c1cc870705f21bac36986cb06d6149415a83590c12220c440882d100e1c8c4c3853f15c22f54ac284d30a06046c1ec834503d22164060868d23de179c25c85f1092643142168bae8e471824440882b039a1c1c38086eb2a021c72292c36b0e0200140e68183018e181c1cc87070dd61b4c36594cb13fe0d643048883110220b43d58521100e20ac2928617182e5404afb89b30d02176c39181e9175e082c4e283450742046c570958525c62f54061887b0b0a12cc80b45258c0e1c0400281cd0306031c1cc94cb0c12220440383590e0e1b4c36589870a7e2b845ea82372172453cac2436b8e0200140e68183018e181c1cc87070da21b2c292852906d6532c5ea8609110614fc2908c172a021a042ed83d90b0a1462304c1cd0e0e1c043a092a30d022b844c38c1686d7181c0e685290e021bac17c80050306031c1cc82b517aa1c1c3a1888311021484415853f182e47348dd88850f12220c416852917aa280c4ff85350e36424486287c3175e1d949c080dd01a62fc40ae81a2856b1c1c4d786590cfa2af4a67934311060dac10a909101c22ecc15a87c30f660aea303c3990c0d0066a1580188c0f073438386eb24120012215c23721710ba63e581cc83a30e6c0e687070d9651ec1ce910b06b2271495981e92a7e08c439990b8830707440c1842b039a1c1c29880050e020be4375897d0e86220444287fd100e20ac3ad928922d61c842f886070bea18245b0804913e65614174497d872642ac93086490ca605d40b88a6a885707342988707000a0be437586d30cc2488c9069279240e21cc1c9839b0ffa20acad1842a830707440e685310e0e001417c86eb0da61b440c186612446483493c920710e60e4c1cd87fd10562b2c215d1bd251245ac39088d316d1060e0e881cd0a621c1c00287010dd61b4c215843f0cc645cc77c8821110216443a1929d03520e4c0c191bd158d10ae0e881cd0a62162c38086d10d9610ac4b2896328f60dec1ce910b06b227149598ab128e63e7c0af81632a7e194c1cd813d0066462c7fa442b8b1625f421549df8e0e26bc970927c92fb074458c81d1073a277a174d2b5130107460e888850eb621fc43788811056073438380050e021b2c298922322d649f42f885f505d23e0c4be95e1256a4cac55d497d8e020734383882b000a14c48b585f50c12181c375872105f225f27c1cf8315ba1a2c76c4f838d0e1a3c57042e9800a07340e8888110561c1c8b585f50a6249f4174868d0d123b62174c1cd000a0744440882b0e0e45ac30485f50c0e1bac298872110fe21bc91188850eb61c0417c82e912fb27cc4f78b6085d31b2c38081cd03a22204002887f10de488c383882b0a6249f48b585f10bea0ba430486070dd61c84442875b05f257842f481e910b2011c95a897d16c10ba651d8b790d0e578495a8b5083a3073438391370e7e1d0c94e86230cf20e6451d81cd0d960ba40e88d3b90e640ba174c701130e2a8a0e8ca3b105657848b585f12656552a0e6cd3b06f607447c18005039a0ba488f4f83839a00140e88e1fa23e21b4366d07720661b3269dc1d1039a001488f886d206641dc94e8d3b15421b361cc844a83a31b340e680050cc240bc4369077206643a469d81d10dd6387c1c48f911f060e643a292790c5a1a14360903711c6238450d909b15893e4638792fa9f074a7455c4e1f839a0014330902f05d321b481982e88d9b07340028661205e21b48198d3b05d207341c481cd000a1984817886d20661b3489b898714f51b360e882cb0d1607340028661205e21d441686cf0d9a19c4a639329039653742f886b508f20e8489c4d3b839a0014330902f10da40cc8749269253a579488592a515892d2686887449417149c94b4a0782ee11aa4efc6cb0cde1b3c3669491096a10b44ef83590d12271450393b32a0e11ac0bf953e940f0d6436786cd09264784a4381b50771277e34482cb07421ad44e29129053a124a41acacd0fd30e5c94c47bf9f3a387c1408f828c23) (ReplayFast.packedGroup 6 0x57439a8bdf130d218eab28acc8bff17fc0a9908102ba2dda2ffcc1b202e303c37a85fe8aa727f44fc83cf180e2fbc83990ab16ee0e648598c1b20d2218c597855314fe00141ac882729064d5c1ae8f1103b607745d684c70af243bc90750b38e960f3a855d47b14fe41cc1e78c0717de0dec56f86850e96306c334910ea0e70f3c6038bef02a605748858b76a0d30f3c6038bef20930e1c2ab43e187c201b280bc661181d3f7e1c48235072e3f6634284d89f3b12e42de4c078ae2160c6034f11800a520c4438c0e980f55240a989fd13f2059ca6d8b77180e416c5e94c0787321c3c3a1887f209e21bc3a58c1b2092427c1c38a7f165e300e00281db29052f7e40b887714d92f7606591d524b52e6e0c78e2296cb2c741cc8b76963b0dec1cd8ade86db523459782dd159a21fc827936914fe494c56f823726b20db48424acd8e8a1d0c87e86850e1e305456f910d17a50db658e836d10fe494c94c8ade86db0db40a98b1d209e2d945668c1a96cb418482f8bee963b0e5c9298ade959b21bc536d223181d18be26d926724e60ddc43f862f0e81270621693e08d8f43f487588508c6b10341f944c98d761cba1e7c4c9079d10f600287270c9610f4abb456b8e4e55f42b544c9a1563c445b2863517ba15dc3638bdf0e1e1322364c4d30e1e1b223b4c1ff296518d64e08c070c6a1d2460146358c6a205c7888b650ed245045cd47699f3a3f6433e89c1180e3c445b2948d163a0b741c28a6d24a62b343b492a90e893f667888b65046e08d48348acc9f3b3c442ab8b6497f316fcae9480d81b620325e0c0b708e527067888b6513822c741c382dd0c6a205c0ae8bc110da41dc92e928497833c445b289c1163a0e1c92a49c193822e6c31a88171e2245045b249c1800a48841e7c3cf180d114e9508184889b114c313844c937f171c30e47699e220e545b24637a25a06ba264d05b17810f3e1e7866117f10f3e31b8c030ed23c445b2838914da0e1c58e867105a2487400289c1137e0d64a41835d26ae2fe40e581dd0dee2ffc5cd91eb017a43bc3249355079e022c264949d08de17c41e285e697ff479c84492c2906b0b4439983a102f20ee23b4d0ab17f21bd47ce46378c6e20d453644d989b21da435d9308906b3c445b28389106a21fc43792c4906b3c445b28389046a19f432d90ab0ed31d0435b84d88c6f196c7888b650c6e2c74a3783870df221b48c090331fb22b3231bcbf90dea196c7ef886d206621d44168005290618dc0e592c3173518de0028f1116ca520c92981cb159a17441cb92c90be217cc3878bff256a2f0231ac635180e21dc7ef4635a02e300c4428637163a52345cd90ab21aa1adc35e86348c6f1f347888b650c6e170c5364637a02e300c4428f1116ca1bfc31b85c10d7a2ffc86a83972a122b3231bc8851e222d9431a8b9b24a620d231ad0b3202e300c33e90731e222d9432e8637084a2f742bb905b0c6a2f043878768a16720bc7888b65046208dc11a8acd14da0b0c33a925304e22e6c0e592c317f141ce83990ab9e220e645b2509b8cb61cba839c6c1202e300c44290d4a0d3494c53650378e1e1d0280bc8770e92301c7efd22317f13f66a848bff073243f2788cf1122153e4611381e09e233e440b38bdc9d5b0bbc00283590649387670e8f1103263ab27ced1f91f393e460a98f912052205c4428f9d8e8a1d0c89b86850e1e2ffc566910d1781154e87490330aa6154431686bf0e813e461bd839b15993e0e04b80329df348942a94eef8cc24b5269dc7272a79217e3a48005264a4c9c1ac863910be0c925efcbf90df61d24601867d0b7e1d044418881105a215416d82dd163a0014a3b835917360c94443c1cb25851b1e2698bc109aa416c5ee463589aa2f7436384d10c6a10842b4888702a60e641bb48878d7e1cec443873e8f9f1b1c35f83970f9e42125d9c6190402122c1524b69800a010401f832890bf42842f7885f0bd12d861e5842696331dec3aa805b02252b2e21694b0957b083c15d87b10f2e1d8c535c00b03a927ce11b9346930f057494286c70aa125f624d847508dd21ee33b958c8f9711ec1e147518e1642ea399c67125191c8e0d581ad28591c0638493868cdb431441390e922311826862882d10ca14c48b586bf2361181e0e1824a8bcf198497992228a7f1c249c6425f84be431229bc70b23c914962b890ce885721bc81743c7abc234ea1b5c5290796479c8f9923084bf42248f341d1872e532a0e6c66d293d06f612f80d904b10696874920483070e5c21540fb8a62031a049c82d218900161b5818309aa07440d281cd0e0e001438086eb0a4a24fc49d8b79135e196433e860113be2f7c5a58883110221fc29b882d107620ac87a8daf0ba240a42a783c7042206f404980fb0ea114960e881cd0e0e1c0429f8183098321fc87a92a6830707440d281cd0306031c00287010dd60dac29285e724d213022f3c6eb0e0200140e68183018e06940e8836b0a4a1c1c29fc9af0e860e6c9348ae08a4b2de45ae89af0c02277c5ef8b4b1106220429486c7105a1ff45a8937927022d0a260c701000a07340c180c703a2149434288831076069437584c10cb218045a5869906960ac41ce8a9c8a4b22044158883105a2b8456386012a7240845589381157513065bc8a01140a53145f84373a26e21fc174c86f2445))) (q (q (ReplayFast.packedGroup 6 0x502465183a782e235321d2c5cb049a094c9828cdc811b03943ca822319e2168c8ad83a718a20e94619808d015a0934875878319b90e962e592dd19ba088c67880e50f2a1de4692830d247a09343cf8097194603e4089813107491e7e325863b01d611ac0bb817d194632fc07c91b0874f03943ca822319e2168c3bc804f102233741d38cbf02621e7c01e809521ce03d4692830d02251e7e1118cf101ca1e542d188110f3e3372408c04f045203948ad85cb00824ef40f092dd05f20934619931d281204a46518bd319110e9e0728795044633c466e83a70f3f30cc3c1cd2504ae48f21d3d017074e34922d1cd490b96038406a80db01be340c6288c33197e4b7480b8d2519ba0e9e126923c840f0fd41034223866a32241988d35032a0ed465f40e5806e190c326878301ca087c19a833123e6479487c8c890446340c155812901ee04846a784fd0902122c6a48d4701c24c8c3af8d4b042e513c6a843a5876232fa111c3f5040e43bc6a883fd1a8e11ec6a742078b8e0c7c92741f38b8e1a4c34a86171aa10396678879f074a0ccc07281f31aa2083410381ef037633741ac93bc840f34d413f83b31a0507ce321864b0b8e420c18f81f18822123a072c3331a6a1e7c2e381f100ce04c409a8cbf1a96168ca178d47004e03944088d5081cb515c2ec8c5103e6039499b41f1866634d43cf80370b96088c1038d51226247ac0f881bb19ba01049de822503c2487c692907f18a2034c06783a6a0ff01442e38bd319460da483f8a3a83e34d040f88c5120ff17642458d46840f081c1998d3502820144025879f045a472c66e81bb268207bc628827b04fe032c681801b012a0c7461983f520fe1d7a8e5c22d0b9601040458b7707ea35243af80db01c20e9e61992dd1a05088e104820d1a06477c6a84207828201442e38083074e081c104820d19ba340c6a88223239d0e9e06680830096171c3af9131063e35421d2ccf1009600dc36b86e519120d2409483a51a0608246a791cb074e31440c98cbea3970e9c65f80dd0ebe12046a4848b239547ce114833121f20cd414a8d351912067c62851eb809608343af51e58096012467883351911477e2e386aea0ff036c0678d4918a2013c83f51cb87f2351a898c3f522620ff48e3d0ab1a8d470637286cf064e4c1a8ddc3f50456493a80bc64b0c76405c98051b18262044a8d3c0d101ba31328d1c5f50be60c3a8c2d185031a063c62151a18b8e1d3430b518ba83632f28c2cc830332311a8c1c03f0b96172404e80ff0065306e37285cb0d9e2da4192832725ba306a8bed5410d69453e8a78d52a27344e46605165a2ca10242038d5ca2cb4bbc6b851518b924f0a8a7cd670bb233d289cccb30bb2334289ac6610dea51e49115131880610246a5512f84aa095c66a512d8b9a338c2778c64a0d341a46684c6998d2341a839c64d0dca41ca51bd2ad146e4da2894c41d0455182637d8608a1df08b45bb422b845626fa875c5cb2a1543a665a82511975431e326863b218d43766178d250892349a869c5c9278e0f542bc8470a19f309465a8253196143361408cb2990332046228193193143061108202a17b10744df50bb843a43e2859c211042a3352169cced0bb2345a111c5cb0082088c16981e0a157171c2e4851307e541cea44838085271b5c37285c70b960d0c149930ea0d34f646585063a7f632ea824c30b267540ee37286cf064d2f06325863b17813c462e585c91e2140d61858ce28a0703742814c6998d213bc681501782fa11aa7f0c0830102186a788d3b92269337e36b86e5052e0a541a04c1b81fa029a60accd1234232d2607c27503c1301e67285cd1a9911c6325863b0b92104c23883d497df32fc6198ca301ae04c48b24bdf99be356c2e68d4697a70414a0c45dd8e121bbc2fa91df0bb92eb6184830b1ead2dde20d89be96cb0f642ef44cb8832132c2a54b61883245422efd13721d6177a597c0c7079d2c7638386f101f606949cb4adf81f61c82566d53b20c529fe26f939a94db44dc51d49fb80ea01c42a149f98d120154027842d226127de03880750a95261e384903490c701c403a854690bf16142a347b98e124d6a39ac05100aa148a2ffc39925464144842455388521552260c05528b90c4e216845f077a124a187c31316ee0c3c5f789fd13f213042a691f489830c4c5bb830f17de27f44fc816721e10c4e2608313061e56f45f744c1983629b4436903309810c4e2a9858b0e9e0c3c5f7857717a6134c3878c0f0b7e1bec1898b2f05ba215444084c08bab1bec81d43138aa6303c37d8bd3062652344408bad0ffa2d82260c39915990db60a092a0861f17fc187857d175a446440b8885159a1e2c431430f8bfe303c1878a7f098221fc87a9119175a51ec5b2836d16ed1306607830f14fe2b3489b8b1d182a2ddc1cb950915bd0c3e2ff855309822ddc1878313165e074c1c2824d0b163d5c0f281e7006200b4044808507a604642a58fe11cd613bc7f24313a26e305438a82e710bd0c3e2608b770bfe27ec4fb887f21ea06f4597948d22822eb20dec8810f72220c3d3882d0cca08d416e83850dfa074c9568259061e06f418985d50806085c8be44c1963a130456645ff983617fc597873520922dda431cb1d16ed154619085508bff306c2ff8b770e6b2c7443145ff983617fc53f8389046a) (ReplayFast.packedGroup 6 0x85499d43a7816200448a885a30c8618ec2e5817d02f64f1c04483b7076a40ec35a81e327fe1e5c5948d0f187e348c6998ce904aa0e9c63f4b298b8e4fbc62891a30c022ca23cbc5c90d9e48841ea45a38f2a0042058cbfd00221724623943f01610e9e32686e50c761b3c0e5830b065209cc51785a3144d02c63cf8cd1074e32c41098039009e010c661840719464c7c6638cbf196a322407080b10f2e528464180fd21ce0254867833519664b7c17c93ac816303d464c876f199217249f883d5184a10fc04780b0997f328c661804f0086172c2e48cbf01b6309404a803301fa0ecc1494cbf874e32c43c18cb30376039c651931f198e03d46688cc3080e084c01c804f0086172c2e48cbf184a025401980fd190604bc99e4cbf9966012c64c8cd11986101c6588213007217240478cbf0ebe456c66ed45907a932fe98f8cc702760ecc65c4ca399a2330c2038c63197e309406d8ca319ba04cc09a8cb92abe331a66ec3a719621e0c65981bb0096334410980390b921d7c8ad8cdd193230cca244cdd8f0632cc073809d2679328e6618cbf184a036c6318cd1080e0e9c65882130072013c02186430c9a18ec60a86b5219e09cc45b8ca317a6320c09485c9186621c2651c8b7184a318c64c94090ede1d8c09a8ca2997f17241ea84651991328e98f8cc6991332e4668871b19110e9e66883a7197208643cf8cc3080e172c2e4931f198e04ec38d8c8925ba43ac612824d07aa4ecc06d843f198201344384c898c8618ec60a86b5061d0e9e668879f1986172c2e48225277a0c6c0f082f918c64c7c663813518e64fc401b824d080e193431d8c2504ea036c98e91eb074e32ca639c64b241e179a628c5c727be4fba619c43f07a92ff6008879f002203043218bef8c962dc2408c5c907aa357c21f846528c630d21d5c19d075630c2405c6430c96124a358c5c70d611e7e20993c68d631ac48bd47958b9250fa3bbcd690a0232422f3c5c907a9168e37a85e6844704fc95040d58c96190c24a408d881e42aa008c0111a9901a65ca815d16850046008859b1a9d00460088c730b8e353c2d184fd0eee352c11185171a8e01341fd8d4d02ea05ec0bf8ca31a4a32fc6198139006a035c06a940b0ede202c3b1808d0b1a35240348d1506360cd484191748f031b5c371805100aa147a3bbc5a31a9e144411146358c761b3c39e4207840e0f3a2d1c01118e652fc111cc891a9a0044639817b044632fa29ec04f24dd0e9620c9406857b10642a44223802231cc0c68193194603d462842078b8e2ff20f9c0fd21cd0486356861681eb013c8c140e58b8e172431a40d5849a095c12a8cdd21d6340a046c0fb0a790046008808d1a2a044410a82111a06470466e4011802235240468d150266035464480f70446044c07280e10526340a072c0f7009235240468d15026600dc2e385c90eee1df43c0876507ea0fe46a383f309fa048206ac0111a92023468a8133006e014410380d50efa0e940728c51008e1d7c3ca82bd19ba0c2ca198113194603d400a81d50b4607cc61945a38b96172401e8f82857b00446a483a5040e02340728c5102221b943678327011a04448e08d03008e345409980370b960cb49e681e519e2354412682bc81cb03543be8051011a345409985a319ba01045e98ca301f2039408945a381aa1df42d18d03002235241d2820700a2023468a8133006e0c2ca1981131946002400a8bd30ebe00f43ca8c3304a607522d1c08d1a2a04448e08cdd2866328c66f949a874b038406f8d03076e32fa06ac0111a921e641d280e101aa168c6818c5119e21e0e10e83a7852a43e21d2c03700223524103808d1a2a04cc3b2804718a201346a3848b1a9d081e1fa840507f2471c6a540118022328c1d28cbf031e081a1d2c3b71a06004465180f9011a3454099822302261dfc3e2808d1a2a04cc8484229811e03640564223811a039468a401180220e9c65f4011802203441034011811a3454034801101cb0c2469240698b8e081410c82151aa2340c358841b0c3500461118d3501ca1dbc3d88229075a023408886e50d9e0ca466e8d150266340c1d28011186605dc6a64011806e094c056931d11320044034875e874b193431d82708453023408885cb2382340c11481e5065a09348c88cf1057609ec14091d518a108a60468111207503960468d150f8204cc1a8408d811a039465f83a91a6a088e0cb82079a9e120462840e5874e03920f9c2571a49052e14b91d481cb07cc65f80e522b6328c0a58c33040e0ec4681420781b20e94a04414b9946081c1118d030296349407c80e50ef2044c17c830d277a33720a5c14b011a03b401e80e50f2a04d40948d4b19121064849915719e2089466e8d2504a248f2111c08d007a03e407287790452088c08981350252352c644841922ad088e2e592dd19ba0c346924207997e07ce65181f3031e31420f9c08d0902353a046c0e50f2a00dc1118cf10096168c0468d0304121e0c65f81310f3e09ec1408c51282607cc3c1822319e2023468182090096081c01b8c33074a2fba0f9c08d1a06088c6788037009603943ca85a304121e0c65f81311a92081c3cf828118a209ec0f987630fe64754041807f22d212b46a5858b0a951e7e6a481f3040e47123c1c08d1a0603943ca822319e2168c8ad8783186605f46a64783874a)) (q (ReplayFast.packedGroup 6 0x31d491e824d140e02fa0ddc0df0162172c05492dd19c22dc43c18cf50376025403180cd26721e4a058c0d101620c5c05485cb25ba312401e86430c9612641d3944101a202c462b800109de31040bf8c58874f034462980010152048462f85cd0dae1b8c62183a7083212e462b851f0a0206b45de43a781a2310c00080a90242317c2e680cd0b8e0e9c62b93d50a022f144b585d91896087427782930116051c62043a781a200040548063019a0e9c625943d0bb21f943d09312874f014c8a68292862f0344058847b18b502c60588177090235ca058c095090202c214bc297019502c605480cd016232aa090c41b0d6102c60c880cb052e3502054c0dd234e037c68284811a15019e10282170426019a009c5c7024100461fc87648003004498f80110f2a004418b85c927e20002007c5cb27ce4b748ba40018002004c109800f040a085c1d980678c9a18ec2e58c0f19a9004e009800100ce018c102800f00220c5c8a880b10b964fac63f83a7277a078417c824d015230fc98e94468297039c0a543a7816245d419883351a8a065464b40138002003c18b80b1063645d40ba83350b460c6c8ba8335042632140c68c9a8003003c008831722a2459405885c9000235746b880df00260e9c9f883d5186e05d421f8ca728921dcc3fb84af0d2a0ecc68343a7800231cc6aa80130162004418b91511aba037c6b88c8718ee00dc99684a6802700449d9800f069602a41d38001186e02c4008831722a2357406f916501ea179c21f93c70026329c0c69449191e1dbc3b18c8707bf0d649d6401380220c5c8a89165000202a461b800f06960e9c07a85e7087e02c46ae80df0b9602240ba8c870ebe456c059824d03c2338c12b93fa8003003c008831722a202c4000858d002603741d98d04802702c4000800f00220c5c8a8916518e603d409c85c90eee00dc3af806d22b61f9c1ea8011062e454463980b10b1a354c21f8465186a02bc009852707bd1dde05880010b1a003c008831722a2459463980f502720d2c2e493f107aa1ddc1d38c35087e1e3ea34875e800300442e48c33062e00448a89165001e31cc00044a78f1e06bc058400181ea02c409c834b0022454402185c9278e0f5403a846527ea0e9c3af806d22b61fdc2538d53186a512465280af28c6000462a850117a632321d3c037007200d43cf8c1e81eb0ca419a8c8a8153004418b85c927e1003e00883170b9202a400780f527e230fa07ac011062e02a400780b122a217241ea8465186e30d4616871b0b1a15e41e740a98dae1934372863b0b8e172c10280f5042e0864109820d19fa335c67681e303c2470402987830152426207ac2050b96348c10a820b0422343c67d8ce900a61e0c0f191c1052602a60ba8c1a801f0e9c0588cbf00220c5c8a89165001e02c406b803500224ecca2d8d5a801f004418b9151001e0e9c05880d7006a32fc8b293b328b6345a007c3a70162035c01a8cbf00220c5c2e4800f015231dc1ea93b3087e3554996876f01e91dde63a8175194902a638d83cf002217242bc83d4801f0e9c05880a9197e004418b915122ca4ecc007871b21a60f3a007c00f1aa90e9e0588cbf00220c5c8a8916527d61ddc9f283a71a36003c9d98d54801f086405880d7006a0044026932d0ede00d43af87790b9617249e383d5011210fc0578871001e093408981e120690e9e0588011062e45449f580d7006a1b5c65f80430dc6171c2c68d190e3608646288c731aa64cb43b7852710224f1c62a807501122f4c1d3851f229e2f3a639d3b3002131460588011062e454406b941718a24ecc6a94c51811e00d42e4932d0ede33723bbc0b101ae00d465f8011062e45442e483d5276610fc0ba9417011e02bc3b78777265a35542c68d528eef1ddc10c940297df085c107821519d20c6c69140f5815e518c0478c5701ea329a3cfcc27063630b23bbc2190426346418d8ce083e701440f9431780221724a1f83168deb06bca4a82ba862f00443cf83168c6b04e40958c8e862f190c008831717dd0ca6026804b19e50c5e19480b1279e0c5c1e744718eee355a18bc6350652171c18b8c19062e02c40d485bd06520044021804f1e22171c5f5908d0b0a2f3a18bc3290022013c0218f11226e220c43f882d062e11c48618be488e3198437a85cf0e9a468a18bc011226e220c639882d18a2013c31a83290086337c372863b0b96172436784710bce300401994b915061bec18b8b328bcf179c0084c7398e60042238c63518250ca605883290022013c0218f1106964f3c0d4864b0b920f5490780c70c6a11c489b8881105633c4a7b91cd222a2f2a678c6810e121bc478891d306e6297c3349395071241cc5aa44718b8e11c45f09275181911c61a58cf10e9a11c2678c6f10c022d2a238c5c717d2171c3a59275182d0ca6194847099bf192c2e585c903c2483c1ea4cbf8272322609b8d1a97fb081487c917496e3037c9fc44718c9600443218b708653322400885e70dca1b3c2e593c70112192c90781e1065211c4a8c93ff17fa190c31d9374991300449e380890c9617241ea920f19124eb41d3930e8b4732bc0c68c96874f1b5c37285c70b96080c15083428163004405885a3074e18ec367873d0c860edc0db93c70826328e35a874e99131b942e586cf064a0784628c089278d2ff65948d768f2f) (q (ReplayFast.packedGroup 6 0x1e403e84af141210fc597854b01f624bc5009179117e094c2cf85990afd167e24b86b31f7116661d082cb2bca16647d1459780f201f4504803d0b2e152c07d83a106f636c42ccc3991279165e504803f007a010c2cb852912fe16146c284ef1b6d165e2cb8079007a01f46e1885f1b7d165e01e85ab0b363702257ca0900f20104021807d095e165c2a580fb1ec20f2c4ee45978082010c2cb859f007e01042cc8e4f09de3dba2ccc04100863d8a2cbc0410086165c2cd8f648b2f165c01f8041089216a42cc8f6909de39322d4c03f00823dc42778e508b2f010402185970b523d942248f6c895f01e401f803d0082010c03e8d811b32368c2778d9f095e36822f2d0550e5e0e2447445e393ba180450045e1884a47a22ddc049236d16e64f888af1202074ca9945b7a23a0bbc88682010e2a21822d8c6bf224d167e7b18f730892167c7b5459d8b7e457a2a1c2551e8114f60cc8e968a473b2c6fb8e8c8a3b3c847958e408a0719dc13944af8b2e152a253c1371cc5125e01e80432a6a4012246c257112d121e38485f722d50ec62f8860107574cac4e543a7836e062a18bc5bf107a1e8c8ca42a192924082130c2dd0dfe199c13042978e2e00141738d3a84d30f2c8264261870e1f1c1b841d58586547202fc65b220101761cc82dd070e2f6202dc00505ce56fa02bc2390cea503a006c053009e194c32382ae8017012c02387b51d423774005805700b6362c02f800d0cde428402e8e9d1d8e01647538253116e22a40ea85cd1d7a117475a405981ce573a006c7b504c2016475e804b1d42017c005800d21423a7402d8d8b089222844a582530b9a3a9c3528ec680b3012c750805f001600348508e9d00b6362c3da840d0d561a8c98a8ea71d8e3ad412985cd115100360238ddd0f6a003402f805b1b16012c75087b52142017474e8ec703aa27444ad85cd00b24c5475a405f80b6362c005804b1d421ed433b867100ba3b1c02f840d00b23af40ea895a80bf002c33b80471bba1ed498a8eb5001a1ed40258ea1001619c402e8ec70cee016c6c581d50892256a02ec2210822178430d405b808e377402b941280b310342058ebd08923ad202bc04b1d42011c6ee82951d4e09ec003805d1d5e0a5c02b937f1b15015e1348e9700963a840238ddd052a3a9c14b827b0016015c02c805b00be0a84980826d02f23a7471d830d15790a860258ea10402002c02686770bbe22c2134c04b1d42011c6ee82951d4e09a414bc04b1d42093412890a11d3909a60238ddd00963a841508eb3052a3a9c13d800700ba4dfc6c581911d0a05dc7614261a89a3ad2006c47d1d79002e0238ddd001603240238ddd0f6a32546498487008e377400580e700963a8400680e91d7a02043da8649038a080c2f08ec70d6a075446e839d126a0fc442c870f12e10036005808100963a843da8261038a00342f2820284c3011c6ee87b5192a324c243400d808e377400580e71d4e3acc0748ebd01c6362c040804b1d421ed464986490ca6071410185e11d8e1ad40ea88dd072e51cc49a9095116e4eac1298e9c8017011c6ee87b5192a324c130848d0141002602b800d001600240038059061a2c6498b41d583aa1a547534261808e37740258ea10f6a3254649829d090d075634980471bba012c75087b5192a324c073821d052a0b640ea8487213a012c75080471bba039c14a8c93192a1ed40ea85e301410756349804b1d42011c6ee8295043a039c16c81d507663aaa0eac26b1b16011c6ee824d000e016402e93190f6a002c64a8c93049a09a4243826103a909a6126826903ab3abc74e830703a906ee10a850281cb0c2c7364015815200540728c8302fa3242072c015015203940bc817f1991039600a80a901ca05bc0bb8cc881cb005405486e30dca043c03180e50dc61b94087801502fa06ec0cc8ca8837705f40318c5880c335a40308c7881cb461464c40cd998e13bc6314065998e01846314063807a172c2e4853c80c313bc0004015815200041e280cd01b206ec00a8cb51a1205ec63440158526033406780a9002a1e0c1d88c46802b0a4c14b812103764f5407280a900c201940318001062e0ec46638cb3227233041dd850107c6125c3f2801528510c5e14980a90762320a14bc297019906ee06681bb052f036c0548cc301b20edc68241bb874e033406c80cf189a11f414b814d083206ec18b43a7852e0ec414943178dae1b8c24085230a850a5e06680cf0152311c24080a9199906ee06680a903760a5c2db859f19990a5e06d80a90b72330a0ddc6d70dc606ec2c2851c8377033405481bb052e0e9c1d58317190616c464843ab998e16c46b443a780020f14325863b0b5e11ca18bc0d9019e02a400085c70b76311c65a8cc102421e0c280913917060f2c5e242978376033406d80a90c86192c6618d5f0b3a123a0ddc0cd019e036c0728c550916358a066c0cd184206ec61a80e11856307c07b80a9184a018c1d891c1185a4ffc99d41bb987606ec2408c1c837730e40548c2501a630ac0b881ba819b033461a80e1185602a41db8c24819b02a461280cd183a034c615816d03770eac61140a98152035c0688c1d27ea03362408c3a81631f9ca1e40a98152037c06680b116e2013c04a87831a4e33d40dd8317194a0a5c0c88d38862f172c96e8ce100020f14325863b2776) (ReplayFast.packedGroup 6 0x1e403e86210e0e09cc342803f0dde196430094cb0d324dec1cb884b11d21f7c07285d083a301e4139801b00ee01ec16c8317114e074444d431780f601e403e862104e60c5c49388fb072e139218bc0410c02532c7a1839703a623a200ec01d00f22804139801b00ee01ec18b82b105b228244ee801d29960e5ca3d893c862f007403c8a0104e60e9c1598316874f00741398a090e0e0e9c1d88846874f0e9c00e8079140209cc34285e30d310e9e00e80791402197c18bd51d117d01e63a4801d095e0c5c1d38079007a01f450484d904a61d342a580fb1b59136600e874904e612bc02d891314121c1c0aa893d00820e741cd8f4e895f00743a48317074e09cc12882550b52007401e8041070a24f41ce839b1b2d0c5e3a4801d0b52007418b8273074e00f40218385127a0e6c94e887f21ea541c4b184af2bca2692257d1a90d7e40e218bc01d0e920c5c4ee43b1a0664a8a0aac2dd02a90c5e00e874900b6244c13983a704661a1433281d3232a0c5c3d287df07624132222c39b1e790ec6210803d0082010c79d8d950d661aa4222846f12c50c1647d89d506160c1438384ef09da4bda1d3c01d0e9200f4020884d117d09ce02d801d00362394139874911b509ce00d88c50036235c32c867d0d261bf401f803d008201ec03e83a7112209bc15888e10c4209cc383860126f6039618380e4874f006c46b81d304e7006c46b86590d261bf42df803f0082010c03d807d11c21884383860126be17447298f67104e13b49b8401d8036007433e865b074e12bc1d884d9112209cc462838b28da238226cc01d0dee07560ea929c895f1bdc00e865b09b2166402d85b9095e226a2dcc01d074e1bdc33e86770cb600f4020804304de11d4158846f093643845a945998036166402d88c48b33006c00e88c928de21d441d83a709b2224433b865b0cfa00f402080432a3a0ac44be869a89b3007432d867d003616644648389046a0e6426c45998dee00748bf805b11d221e449343b1807a010411e8f58874f0e9c1cd8599003a257c9db83b110fd166600e91e70b2f21b4281d03317b50ec6827886f07610e9e00e801b119a479c43690330a06006c46691e710da40cc4708707074d140e9db88e086e70e5c1b944afa2b2460224bc7070e410eae11e940e86e708dc7ec436b8712136200ec36b00b6006c24b83ab0e0e238448595a912be479c436907706e624dca3d88bb003a275224bc03d008621fc827886f23ce541c1d8c05b00362334476837320aa2464a3d889e87571d0c1d3c01b25460e6490688c92bca23421b5c36b10da40cc00d92b086e70e5c94d436ba3ce256418787070dee0dcc45a836b241a265a1b9c01b11b601048bf905512663ab4482436b8086576a139c00520d507568688b52803b0f2c00e40c7910620ec97c40578cfa1a6200ed0552112413200dc1d500ae006c00e8707007a010c0638373241a21d4436882d206626bc13985f1265627944c8950712a20f2c1b58001209a25b414b890084e7006c00e8707018e21b48198743072621cc4158875105a075437683730b7e015c126872b2a861c7c38e834b09d6215416d94e116d216e20eac0c710da40cc89b801d018e0eac2f888731056272c810910d12d1031e00d80570cd20074376837b00b6179202bc05703aa006c00e8707223a059c90688a480af006c02b81d51136016c8ac405780360074376803d0082015c44d823922f20b0c4998273213619dc43a89192aa6249a02bc01b003a1bb43838057018e19f432d9394818f00f402080c7047245e4161850312b1031e00d801d0e0e4834376803d0086227c45288b5086219bc3a6846f018e03ec4c640578036007437687070cce0e6493c401d803a075445d401d803619a437b83a1003a1cbc43a886d105a40cc89b89eb2656080438a85f1138a242c95689d4803b0e2c02d890a803712bc1d883a700ae227c1bd8497007e00f400e801b0afa05ac0c444af87620e9c01e804112c622fc11c8677058609ca1d8c3b114120e9c4b184af06f624f2257c05b122612bc43f904f0b8512be01e8043135e541c50044978ce600f402184310ae611ca1d8c3a7092e016c47d837b124e0e143a589d500f201ec03e854b01f61d2431089cf1fd217dc1d84497892e165c3a580fb13be016c257459783a6125c03c804100fa0dec17e874912661d2c1c2854b01f63d52257c7491209125e4af948d1216074ca46890b092e0e1449b92210da6484224bc079007e0104021807d1ea2391c2778f551eae15ec2a543a7895e0e9c02d849700ae0dec2cc911910321cec2cb88fb114e4adc4934597a232204c3fe8815105a135437887070b7e0f2c331892d1366173c21188550be20c142cb45998082010c47a8989114a248c1e581d3070a3d422cbd32b1201125e4ea890b133a24b40e9805711750e9e21f807900ee01f402b805b0aee0e9c2a5859701f6125c3a484ce8b2f010402189d51176242c1e581d31ec50e9e2bb803f007a0e9a257ca090b32165c294897f0b0a12bc4d28571007e010c2cfce7509de4022257ca09095e446440b8885135e28042cf85a980b6244a2cfd179117e074c4ee45978b2e26948b989dc8b2f16642cb807900fa12bc50485a9117e095c2b8859f0a8e16147f545a9a2f228044ef89dc8b3f00f40219019200a1694a9a45998b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c9aa481980364ba2409c01b23390b2600d82c89023006c8cd40a78036029a167c01b059d201600d90228fdb006c42047e58036452a3e7c01b22051f2600d90e68f8f006c42d47b58036421a019c01b0065022e00d808a8e8f1a143a347a59b4e3ecc2248fac8f470954892479f84aa09446ce47959692426a3c9c26706b24eaa3c7c01b08321fb23bbc58b1639004602680108ed744b4000462f8e1e18ba3a3c70f0ed513b632884ec8e071ca482146638d0a1f3a211c6fb084516de331908a86eb1bb440241ed870a0dd2094c12903d9154e1fb945080b30a5402c43a3874616da004c2570011137626e85528dc3138458646b185e655fa1aec00506b91aae00292408d4b0014a4146a3800a509a323c00526ad0cae002832a864f0014193461b800a1c0a005c049001517a60c8955a8bcf00149cc45e5800a475a2c0c70f23e113b632091e086eb1bf41ba43db8e0e5332001c12f0005029632580a4860b4e0c00041ed81ee044a008c0df0021047e2248304823b21bc82782dd269a18a41b7410986920d0408494e2801b013c02a8491001a162421b8493293e1a24346811d11be25cc76c839b0e8e220441589fd10fa274a08ec00d00aa013c2488589086e124c346949f0b32047408f88d5136e4694441882d136217cc9a983c508d643144a3411f80aa013c248800d0b1210dc2cc811f009e01542cc8491001a162421b84930c9219e408e81ed226e21fc43787b7110a1d6c38685c109da250c4b28857264a134c48e91db11e107b602a804f092200342c4843709261a344b789ab110a1d6c2cc802500ea13b496b8954823b003402a804f0922162421b84930d1a166437586b7023a449c43f886f0f6e1cf44fa411d80aa013c2cc811d03da1bdc4e341ed8dd61cf208ec6b7001a449c442875b023a07b4276894283db1adc893887f10de1bac00681ed0f6e260a08ec055009e12440068589086e124c324949f0b320f6c35b912710fe21bc3db811c89db1274276411d8d6e449c43f904f0dd604744738857264a48cc46588c70b86224a08ec6eb0e7a2594447849d02390f6e35b8055009e1244893888310761bac0068589086e124c33c949f03da48dc1ed88e71186197c15986990be627821edc6b70b0107b602a804f092200343198588801b00340f683db20b62514012807507a201c4027805100ea152c4d0870701f61bc44979011200a38bc75f8999088e067c93c874913510f6e0f6905b0042007c2f2816b07b601c40288075084a152c2dc89390e0e03ec7518ee103363afa2f2c04f00aa16642f285a921ed179602780550bca124c32992b28bcb1a243a745e3831e376a2dcc15d250644f21edc78b123900360f68947009e01541ed8691293e003432983ad232d0f6e82d898500a623541ed90fb136d0f6e3868a4683db0154027842d0b32047e235802500ea0f4a08ec05500a6011402780511d763e2c8068e2d023a047c0f681eb07b60f7406290248b5301c402a805100ea1b2c3688b028b3318e431f849289f7065c0cf8e9089e71b2c368851e89db013c0288ebb1c5a064c2c944d9870e1f22257c139026e1c82246c197032a3772243c053009e01441d0833f07660a92222c4b3236a1244a08933088671edc1d8d0d113550eae0a09423065d08a612a8228874f039c8ea842d05310d4e01a878e864b0524ad543178e0e1c345f5430581ae5122142c3ff080e4002139c70b0a5649f20f1c67104ea09bc32481cb22f9074600d86e11072446a072c005064901f6097812d1f9d01ee07d8b2f0a4e2d3a03cc4fb0d7213ca03bc67504de09d40e181e280b700ac2198c01278211ca021cdf1050a3bb2020ce0305023bca01fc65308dd00f632d95d0803b065c0cf8e868037007403c82730d0a00f400d86752a3a503c18789d5056208f432c8937072e00fc4f585f326a243f201fc01d003600f402d890b0cea503c11e893705ba09cc1cb89d50dfa16fc03c830f0cb21924118951d05621a1401f90d51106220492c88550e26134c4bb403f803a006c01e8675281e01e4324807d0e0a1c3c8f783f112ed006e01e88bb04e601e400d803d05660c3a00dc05b007a242c01e88bb04e601e401e89d500ee006c03d82d9007e01040e98e451e760c2479c83a9088900f600e80e5007a19d41d5403d83a2039403d807904e6006c03b804105b20e7422280e504e61a1402d870700f601e403e862103a201dc00d82d9062e0d4c47d86f3114e00fc021803d1cb233fc1828f98807b00fc01e8257061a360a1a9c03d00821bbc32c86011e864dec6d58fa1060e123218bc07700f2006c03d82d900b609cc02089cf120a22d41ce81d308890746072807b00f201f4310805b04e600f40208043056254740e889cf120a22d41ce81d307360d4c12a8d9683a30ac4a8e80e500f601e403e862100b609cc15988a7112e0e741cd86010dde1c1c0208043299e0d4c1838f5e81cb01ec03c807d0c421c1c02d8273007e01040e880e505620acca8e88a71136225c3778601072e0554a6683070612394a0e8c707003a01e4139803f007a273c49989050b7e1bbc1cb82dd259221fc827908502a653ac0c48577132d039603d807900fa0074310805b04e61a140e88675281e08c432480e5124e0e5c9db888311021eac415874b050e26b40f4848713961c542f440e580f6) (ReplayFast.packedGroup 6 0x148c0c7818d1ba914f62e2853d031a37722e2ced30a7a3802264c5c511f10dbe20984ce846b0e2411a866909920dba2dcc4250b71265e00285c70e2a4db20e8c6e503a10dae11a836a932319a47ef498f88264cd24c6c1c303bd04d609a8139027638f24c4c6450c9e124a4bfc03727e514f60c7853c92fb021458d49778a4e41d44d5497182363b440c681931bd525b66fd8ef105023bf24b4c0e701152596216868d0925258e0288053067d257e40e859092b3443451d422180a6088404548dd8a160d1231bc4d511b912f683a8bda897312f425c808a8987130c2a1c54304a2095c6d445438a86368a1abc219026e18dc1ab495584ae25462e68382929f020c04482d89293094c6d64947a756079c16382a6927b17cc51b493991ca28ea49bc2b7120524ce74281931bd922ae7f68ffd0b9a3d72417c3cb105e200403c4857910243f2309c5cd0806184a419c39b141d20161cd8a848adf189c86b4383870615bc1ce8a388ea71a249d7456f87060e4c3a98a7317b621fc437856f0f6e29da2b7c3830742285c2b7875314e620145138a7514d2523452480fb125d20161c183930ade29a43a98a7317b621fc8278881100e0b74947908514be054c2bb906114ea2924383849d086e415c2b48a55265e13442c0905c8ea70e0c1c98a75257a21fc3a9874914ed1d4e2b78a6907060e4c455886f205e430c8f3862314be29243a28575118624ca2b7c74d07060e4c5398805110221fc415856f14aa29d43a58a77023a289c173835906ba191c46a8125214240841a285f70e2a29c22b7ca73100a21fc4378a750ade29dc3768b528adf1d4c2b78a5e8ea729cc3a9880587060e4c5ed45db9e9e3efc1858e66870722ac42b8a770bb620cc51c82ef0706297c93a8a74870715c40b38805070520ce42b8a7714ea1bdc2ed95ed144e0b9c1ac874d01ca0c9c93f90a1022221cc4e287fd0e2e2d7c52a45db8bb628e4534883310ae29dc1cc8d3f1046297c49992bd14e924ce440887f0ffa047451382e706b20c9c14b811114aa1bdc50548238732057483745db90ae29dcaf2910b14be054c41185da9067215c53b8a75126620cc51c49338dda1c1c1cc904124f2189c333913d149215d452f4857915624cc524948d244215f451386cb0da21b4c3758a750e0e1d2c53480fb126e297c457922b1472054c16e83990bfe1d0c50b8749110229cc415885722d524de38384d5034a1ddc3fc834b09ea0d048508bac92671d2c53a88ab01f624cc52f88af0aee416c51c854107323fd2499c6f10e0e43b426a86810d0a17140d28a71142e0b6c42e94e0924f0bac0f0443d842a458a21dc43b0879215e2f885f7265629c2419c5db10fe21bc383837b142e0e6c4198a5f0642497a419d249149222ac42b45dba53a44dc50b83a314e113fe385883310564a442ed84ff0e391aae1ce910b06b251fc0ba86aa92471bc456f491f8dde1f7c41585d10e3e072c1a580e4901f203c8d5450d8a1a150248cd1a3104a4d4a364c6ff05ba1b2244fc583113d244e04392429217288c1c48ae8920b0b742ce49018df61bfc59248ff8d0219f456c48fb882e0f041e941038ad2040c08c48f581f24122479c0f72809110e32e883b0886210a476c7070e7d04761c3811c91d315dc91948e589be161c27c462d81be1c8438e84af244d1716316862b0b8905a60b3816891c3014c0e0856491bb47f439648dbab661cb246bc72d0e861d1440b929e91ab0b9c07248d182ee416a466c39725911cb644292bd17b60c3c3a48885257a21dc3a1870f21fa1d0c3a286b70c461a1439688a31831232e95e8bdb061d22b64568a9e91932db457892ad147d22b68868b4c91472f5c8868ae2911b28ec1bd8ada90070014a8b863b0e791ffe20287eb827650b23ddc11106960c9a38cc57d08d516b610d95568133026405f441b8836133a050c7150d1a558487d83f1256a07fc11084f90dbe204c21c921b0932106c07485ad014113e695a90fb044207fc1f887150d1a558427c85192386048c0a187cf1192126237ec2b329f511d605e8475241d174e01c80350ba63654451891f070a23ca217c42f078519ae32f88cc8ba700d401c8d9b1b3e14046c345b785ee1f3a154c2a9293d040608094f488a300ec01b80fb00f10c4646589ef0622263c3a489e3007627244f48daf104e40cc44688af178628ea188c5b711fe272437e85bf08a228ec16e8039007600dc26a954f0ffe1fe4401882d0ece1eec2e983110e3227a2228d47b007622b422888ff09aa1bfcaa787ff105a41344e44451915a232c4f7948d129e19ac46589ef006a00eca46894f084a11443f587fd11a21bc44f445b7919627bca46894f006a00e42db89c891a31354aa748cd806a00e45a348cb807200ec89a89c883e70c2499d401b803607ca464c01b16c1231e00d8bd2918b006c83948c380363c42265c01b099510f600d843c8983006c26048c180362b320b4c01b02d113e600d84f8917f006c95f48bb8036230245bc01b171522d600d90f0915f006c5b148a9803654ea453c01b29b1229600d95ac9143006c8cf42e180360b8244fc01b29b5226e00d94f2912f006ca7c44c78036131a2b2c01b0ac9224e00d94c49123006ca0f488f8036455a43ec01b2979217e00d949290b7006c8fa485780364e92420c01b277120f600d93909073)) (q (ReplayFast.packedGroup 6 0x321620e84190d693206640819503263882640ceb1032e376a45bc8b7260231f253aca751c7531f6344849898ef037406b8da898eb000420183f71ab531ce0ee808a98c73244654818d19911cee39d947c98bb013c02a84908e6f07fc01942ed85d60bb412588ba8adf1cdc2b7873098b71c348ec913698b319bcad74c57834a207262ac39b153d314633191da989b2de41cb8ae08b47168c66849c1885a0a644e04c4b82ba18da499d0570afd0f8e3f083e28b8b17146fc8e8f03323b322e2c5c51bce064c73f45c5831e06346eb453d8a7a24cc2e248a5abea22925b8cc4b199d2b7e37684cc8f2b22a41a146fd8cfa1e5202dc0b700b504263738108894f04c425340b381b202ca29ec1530a790a7632f86fc813f027c14e4acb96e2035255ec40715bd275606e89d4918f104ca3348b78d122b2a370c04f118d10d621a86e08e1319fc92c403980722af22f3c7090bcd0d4e06b835280bb1be402e47138e2622da43ec65310f9312e6a1819119590076706801d1b9e06546f84c49890228220fac1f506892e2e0268b8a941f19cc4ee4a07941e281a621cea903263862581ce2707fa3892412c6911605183e203860e8ba320942e84ba9a026370c2249008853b0a7484b4b49a3ee52bc85086da88af2d245d442a3878a0004151829f08ad310686a90df00ad30f66de86951b8930d631c8641054d30ce52282b3154d30b661680df01ba3ed2616cf0301c23c9a500ca011e1130ae71a8f3103263b0a610ce6b1cca0c1c72740ef81de50e260fd3490d35307632c865f0705249e49381e697b32f647984ba997522e8a60dc38b15d12c6e6c78ee91df63bdc4aa8f0493d706dc2a0477f8efe3cd24e3c9c707051f164f58f02819f1f1406749eb93d63a9a513ca271635305642f832a981f36240c98d7e89d3157c27443e189420f82605c55d03152926216949e944f292472b83071c8928268c28c80939f433462347c581ba1f1247cc8f9144d25c64b88a09031e273a504cde9031a37624b8ce911bf6066476745e3941225c42f18ed097b33b940c68ec297a7194c2474bc5832a065c6e945ef89160a542f74bc39d2a067c6ff4bbd886e10b42bf477f8efe38e204bc097017d00fe320803e8abb15742bf4b9f95a205fc4d94b8b80923ada568c63b0c9611aa538c63b0c9611ca493c327124e0c8a3e4c6e50dc61f22524cb1b061a0c2479c4951809225421dfc415077d151e041807f0a8d28264b88e828c0729c45248a088bf3180c2fc8ad094133a9c0c68ed6940f281c5048f3904263e5a51cca391e492dc69e2880a850709fc1418dee96d304dc8584b638c76193413b4b618c7e491a55ac63915692d2630085f7173d2d1e0e181e4863b510c18e816a963b1f3c2494b1b9e763e3c1858e5896330e24514426d84da5182586c693290218045904b038556194c2494ae995060e1c51f4adf88060ff47ff4ad999d231fc65788f51a45206e40d8ad91cd20c2c7a9481b95b20c241838e4c88cf206c2338c0c95b72b6c15983830c0228b256dca8d0c022a4256ccf491cc20c347e04acd809a012c0238e0894d300a453442858c160a1480783f720052546026895094f7180453d4a079412281a542c6930b8e185c60a4a778bf6182c3b14a75832a39ba539c02b2a1d29c6773818d1d8d292634a8a4893fb41a4867838287f300041378c2b1a02343c4aa8cd4850b0fe4142460b8c06182c2fc8c0a933b27f410882191ee9148e4ce852294d300b40b54a5f806e00ec7384a55902202040f347c9821e1f22524cedf031a3af251ccf010d2a3cca4f2c0df080e458a47cc0dd13c9148e29188f91bc2067c73c4a2793aa2792511c18d032a3b7237ac0dd0de9275607089d49413085c1078215141e3d324f7ca0913dd285e50b8faf07ee3ec250bc40307fa3ea2503ca0f140d028e0518032941f0cb44d84a0987fe101c7d74a07842208647a14a019dea1a5478749fd9e96084c7eb44a7826a129a4f8cf291e3e3c8ca1e8ef08bf7183430285fb181525a6027896893df3edc2018faa933b23e44ce8197032a37224f1c1dd06c60c8a067c9e31be2033c6c744fb9bf613ec78b49eb8326384a4f4c04f01c6022a4f2d2f11c96383a4f1c0d701a235f24f0c41d0a91277697a84ce93ab034c6fd440b80aa102c04549cf83263a024e5cec5032a3fea4e4d0150b1a406a4e3c6010be629ea059c253016525460238dd691e7094c4a847c581a603646bd477f83263b1a056c4092819001e8ad80070159191607684ce829719bcaa340af829602bc322858b1aca31f42c68d6f081e501a0a5c0af0c8a162c0a58d650b1a4f8c6b7414b9a4202bc322858b1aca16346b7814b138e32520a5cd31061204c44798195032606343bf8d4318ba32b43e2814b21223432057c0af199d271e20785130ef7050c2a440af9aca271c21f8d7502e205ec0be8cad18fa30f469880f901b6023c057876f0ef650141da8d20938f1c9c392858b0afe35d24dbc7270b1126ce31d864b08dd1916322864f091d0c6600283190dd103ae13380ea936326b44d8821704123e024d8c9ad1eee08347cb49ad8416086410a8f7a934b0c241868f468faf55441b4877f0fae0e32450c2ef11411dde26a87768e071c4c28f45b7873e48443818f9f0b6d267673e8ecb0326379247cc8f9033a06440cd8dca91f3) (ReplayFast.packedGroup 6 0xe173800505f20e4c0a987270abe11ec4cb86e9067a10ac66e849b019e104c00140cf8856337424d83d700071d94001803b006a0c446da85d91b71000e2e988850eb6000c3a8858e8007174c44287890eb626c44a880cf0f3616542138f010342000c02044278272109a2cac59516ea1e123cdca1705022c0a3c2ce1705023e4a3b2c5d3110a1d6c44187ab0db6165470581931d3d1b6e36d87518a62149c55c46dba65e2114298830e8d83244c66a81190c8a062a274d2870e9d136627484d88ba723fc3a244e9886e0d6446a889103b6157c23d884101924fda26cc0931226058408c818b0c8a10dc26c85630e9e1b4491944d9886e1c9c2af847f019210ee420823b0caa19d43a7442b929e4cd2213c9b1019e23fc3a292d3110a1d6c2c784271c6e064c762442788121d943e187851885000e204812f00061d9478387c30f090dde5b5830f192a2c8a19cd1a31db228ec4ef89c7070a2caa049c85b01250bb6121839f21c50a8e383853125290326209840d0785024e06480930cde560c05d82a305c210c439382ec8547024c064866f2b0602ec218846b0e4e0bb416588d918b2210420b82a31a2a0ee2176d4910cde11ac14fd3b309d9032625a80938126061c064818483db039436d86e7087615a20dec3a90a45032606480f3a60252fc2f140c98d1210dc33887ec812703241ac8093037a32cc06480f30ac2058427481650e4e07b4344829f000a1a241dc839311aa0b9c30386e90caa1c1432b8743054310ac43f40f386b21a24659856102ca1c9c07982cb053f1aa432a82ed0c0e0392079c689196615840b084e902ca1d2439383b907420e4c46a899705ce072c19381730c0e195436088810ffa220c416865701e6076414f86fb25010a7e5d28bcb0a621bc4a9a842683b32eac9618c0c81e72ec49618c12819306f43448cbf012605843a48cd501e60ecc1d481d91a1a20cc14f879b0d6a09042f8822d1082032441282a507b20fb40f485df054107661a5868902a6076414f879b0d6a090411688410192209415283d907da07a42ef8cf281934c04064907c853f4ed461a93010192087c83e41d999fe0ddc3a840f3812606f465f874919661a242b0816109d2059439380f30dee076416583b90726306c19c879b0d6a0a7c12085f1092621041f682a083b332fc3a481d90dee0ee41c98c1b0caa1ad412585f105e20ce415087150c361ba219cd0ff220233d43348a3081e7024c0de8161196615840b2872701e607b616583a1077103ce65984e902a61d2467f86c10ea21a2407981d9912e1aa41d694bf0caa425c19f40f38be2335434487490772186c1eb80f322de1c5419c86e881e72f44679918d231e03cc08881d90de217d462840f39106148415b8881100e062c52a93010956124c07983d920f62f2a0dec09302c207b40de422f9b82401c7b88955203907b625d84bf1022070e0a390a306c604620dec093037a12fc40884bb0d1210dc35681610e4e045c3f2808b0d4e324c11781c30aca2104ae48d16837b06f421b86ad274e0e4c24d809302a61c9c0f68c93053609042b2847b295e13620f6c4bf097610dc1c981530e4e47542e9849b08f61fbc26c41d996f6304c59981ed150506f69d383a1012612fc40884bb086e1ab40b281610e4e47540ec81bd0ba7535c2b28c7d0ac6324c0e286d928c906f6a5f84bf23aa11ec4a880970fde06f20ecc35d11aa022c0ec824b192506f6a5f8119010a4e9c1c981530e9233cc3a886c1231a2f442e08c93131a174c0798c130de23142079c5f516f62ccc0de8a8281270584393867105a2024c68c8cb309d2158464d868904761ad44208b050916104468a80b901e5346604984bb097e34561b0835f0115024e16881610e4e0ee41c98d15196632fc2748561193608ec0498840960b0b4433886890d6a4dbc1e1409385a219c434486b50be21d24ae483c307b2122c1f684110c3a089ca86809322ba0a8651d838715f62cac1508b0481271b0497388831756024c60644d99a32136437b8a3b00f61c3494a4d198dee346495e91371655346643f888510de1d6c8d6906715e9345e27487ca9a2b058421b8cad097608ec2b2884109d211ec9fb475199fe1d443604d0f99fe20ce1cc8805071620ca686cff51fe2163478d4cff873233fa60dc6571a06306c0554d038dda45da1bbc5f106ee1ad267fc39b15450dde360888106ee20ac5b78b5116f61bbc387926a8d831d0c95e870f17ad0dde440887f1056413c1bb8cff0d761b04585926b01551d46440887f1056413c3a84cf5870e0e2450f47518ea21aec1bb8af30de62dea3a8ccf519fe2d443a88b7a99ff0b741bb4cf596161d445994377a10a49c41bb4cf3947629f45968c97183108be1dc829b045d33c6383902b0e3d31465b78ad718a22c9a1c8c38f23660e4266fc49d12ed33767f0841a99ab020c04381191021333ea5f80a30309114ea5f845291b3090446c4cc190fe08d6827886f04690a8e34484370e4e12d4337846b2b060a8c1894cbf9fca3c4c2c68fe2996732cc79846138426184a659d0130b1a4062656c727224532ae700819f1d2d324e34f8c92993719c48824c5587323152129c30b04a6287a64bc399192b4da482892bc899313542644b039606100c1fb8e2a99271a9c32a40a394d229cc08280a2991739ec6f181931d91))) (q (q (ReplayFast.packedGroup 6 0x3ac1618897297e016412091470592307444b94bf0d220ac465985610cfa08bc0fe83e70bde2d2438285f126a2449a120c2c3112e52fc1d68cb3045e0b0c348856102c23354a5481fd091617aa0fec691293e0fb4420824103fa0aba131c201067d08be30b80c3037a0a5419f4059867e07a402c8201293e2d9476c40eb9a1a32cc2af856102ca0584393949b18aa03ac9938897129e52fca5480c3132e06f622b8c81093a13ea075cd0d01d652fc08c897d034e48ca075cc550316225c075826b04c6195434686170186115c1cc849d10362012036c00526d900a601483b90006024c1d0874f02e632cc2af81610e4e07b40368715132e335408c80850c42068e11787ee80db05840b9874f07720e4ca5f81ed1966157c2b08cbf0c2e01b499282e710061c140de80b10c2e054c2e988850f12099c06091d501060f5c14289c903450a1622b87a504aa30f2133c599289a030c22b849d14721e9412a8c0e81634cbc05841bd8cae185c6598cbf061e3b6495e81bd11fe220c44087ab04ce0304245828504660a241468255053627246c9429b861e17d42ec8bc70a4e36ea142c3832b1e247a133c30f257a220440386390b3245741ec85f520f62f1a036c61702c205cc3a7885b07720e4ca5f81ed1966158465f8cd502320f5c042807f03ce47540368267265e1d4415992eb1635099e08180b1938e02c2036c617061e01b476c92bd0c72220c39e85210d961b4c1a281e92bee0ddc1c141eda0da09bc993823b10a500de1878ed9006e209c81992bc806f0c3c01b83770dde468caa140378706563c8f1402981261d3c0148323264e249c04088108053000c04983b910b600a4408807f25420e84408808319661d3c040862114aa062c98083930ac207b4187806d0c721a3439e8ed90d961b4c89b8345110607a429088512bee00da036c49300da1c54117c3ed013607fc42041ed9472272497581c395b61a5440d406d9db20c3c8ae85f5006f0ddcac740298006024c3a7818b07720e4c659856102a632fc393824d24662efc05c86cb0da64754014826d065a1a34244834508a6021c09383d70c2e26c456688f90e9e1cac2e9887f209e00dc142806d093a115c061c9c91e6501b652f806d0ec61f9c3d887d313e20e441c792eb046e0aea01bc5d310fe413c44185210c2e2b3447c874f0e563b6418781bd038600dc1c88237071d00de3ea80c30f66517c01b82c11cb5070e5668a5f12da27249758abd27ad06f655687b915a5030e3e987d50f66030a014c3b910b632cc2b0874f177e062c05c91d511f248cc36986cb0cea0934395839302a632fca4b8271092608c411d83d9289a21041f686170052114c19d81271362185c25585d3110621fc290904f07221f4c3ea87d10f66030c0de849d0942115c3af915d12a506f63e0881b126e0d4453b8fcc81873b6416082b713de1d8a014c34503d200a2058c9c91e5d00a630b85d30bbe21fc76c8a3b209e28e48d989c9161a2caa001c093000600a4830874e8053000c04980290902030a014c0290766000c05880290126062ca5f83ad03731d3c31981a78d9651c2058c02902c2000c0498727137610ec06180bd08fe0d1c12081c512fa04941d6833e8053000c04980c3000602c42188093005211cc339874e805311fc00184b7096202c4014843101261c9c22e8655031605840e183b90536062ca5f874f0c661b2c36983448207040c6d282571e7d040e12a82511b3d034633d89188163000c04980b101872b243a740b18006024c0b980bb137600a40b28153086210fc24d885b0e4e157c23f847b078612c421d83470482181c0e281c7182a040c68a8127010a06e40a8811b0ed2187c1dc8393159a26c405884ab0ea223fc3a28883110a1eac3c486db034e1e6c0618281144e50b47ca40b1936212ac06880b103da285c58181bd050207bc3ce87ad057e182c80d41ed93622b34255875f0eae1f743ce826703de1e14a168a27045e07b2133cf871f1a3e2479b83bb2a2508be1598ed90d060ddc2ee91a3050238ca0f6c38326864492068c1ed01ba034470841ed9dfe034c6fe40b193622b340588a17037a1e6c0f7879d0f7a1eb41aa82bf0bf23f4a058d0b500da3f1c7e98fcb01623df20decf8708063e32081c0bb02c2049468a83450d9618cc3a7402982c24444aed80bd0476104c0c5826f096e214c08b8c728007024c21b8913000606140c385670206191407684810112061c0c28093045e02fc01494bf037a07840f6422fa64e1d3a001c0030126244c0b08125086e099c240848301d215942b1836f0836475437386d9045e0ecc1a1422f84823fac15381c109d2033c2a1932f045d099e0018093122605840928165084e263c1d9843b04ce1b0421582eb0d22090407281c1055d099e01884370e4e08ec13381c111aa04640c5826b0caa11fc2b186d90f29099e11d84370e4e534c08c818b04ce09ac0e486550dce11fc2b144278006024c0b083b9084e0d64360443b886e1594420855f0f95109e00183b90126058421b83110c8a109c20685650ac6126436c8639292e48741968108884f024c0b0800307720c444dd84370e4e157c23f847b078610ea188c18b0f0e09ba001c09309b20e8400140cf81da025a001c1610d82244c092843705ce0d6446a832702e6033c2408002819f158c47086d90689) (ReplayFast.packedGroup 6 0xfde1fb80008db7000401d875f22c6456c6618c9928aa309233dccbb027234aa31ac67b2166083c66b412f8c6a04ba341c6831912331a360c00107fe10046ae46a7990e319a34fccb1197630944aa8cd08d3b190c31d93108d0704ec09c8cb88cf742cc67e412f998e04bc64142a98d220aa2336c07500de133a332c5410005191685388d5067e1c5483246398bb225ba2eec6430c761772317c07500e626fa305c71700da145485345fd8d3a17f22f5c9b70bd50d464d68a1728590afe10a82bf22c20d42096c1370259177628885dc8c0f1c9c84745f98916147a2f7c203043a0cfa096c12d02763a4a2f5d1210b111776642877a8ba7322c2e98df303323a222e9c18f031a3742191c3230685080e19f93a9040517467fd8ff50e363f122cfcff51c5e067c75f43f787ee10046aa45958c3a020c20884ec8acf171c3938437259915961378b9904e9158638d830e8757145c40583aa8abf1c1c9bb872089f71c5c3ca44e994ca0acc56244d9939e32d2144c685051112de10c82131e8912ae17b810e894f146c02a8818894339dc80d84ef201511ae026804708d638a47038e2513ae38aa244ceff0e363c1209ac4a7026a3c2c09981371c7d120e10682171ef102862e380a0860f269472483071cbd11e607091c888d701340238e1488bb09ac2a08ff688a706944af443b8b1e1c7424d85f1280110ae1cb873b26b1109e3428233107d106e38386ed24290f9e914888087af19642e843c3809e015463e43a78e0e43b21c8c7150fde026c1f6873683a31a3c0e8438f8486451212ec65f056608cc12e43778b82316a1b7c4672a050d56376871c86931c1c3878b4e8673186419c92b8868f1c1c96442af89a60aba19cc11b25a10c8ea7883488623180495642eb85ba18ba164d11f0e5e19a41c142bb8cb61bb433e9394855f1be49264103a0a2024a075c0eb02063c72151c9630f290a6e00083c513650a3e29889da844b089419f41df844a077a146c5270a622e1a142cc99033a311a135c5310a4e2c22133c239277d090610a87a2845f036410a81f483fb104c90941fb964a2c543368afe83eb09543b68228838703e40e14095812a504c0fd803281d7040c075419b9fee3b040cd8ee283db123ca51849083cf1b6437381f4839b0b9c19341c5838a0a3c12541c386121e5a011c01f004602f41258346837306e40c88b9a83733b740cb8dec8207040c0dc41bd8596526a0dcca231d09068e55a949c8343190432486b4820706440c68eb281e3363476d82551da9000e07880030b1235ca078c8c30005035e7118eb303263c72058c6010bc902b637786010cfa26bc5a58883069620ec9b283b8813f32045e1959c80630d6456788d4801700c4005838b22cd00c658f8aeb07122892005ca6f070a2d9a001cb2f0016027c0018187030a32cc3a480ad006251dc9d68bd8815b061433a80f317b1021e7718f2d031a3b02018d43501da244c3229301017e103424c80270c724c9408c4003813e002c00180b119663fac3a4818b01fe370c01880871f7a07b412a932f203100c66e1818b01fe32cc7f5874908260f5c1e993b328ee48840188119275a1a8c4298127028e2e2c310899d006a3cc480c8f731faa407c06b80ac810f03fc1d680f1010e0464a3b9327264a51fc99a842b0c7e040a043c087141e244a081c40d2ada41e2058c09f1966002c3a489bb016103ce99293ac815b0c1c056402980520ee2063c1031eaa25247cd400b818e002ca5f81848187332c0618d6081d73b4c0cd8e96818f027c0058bd8818716346b5400b813e002c65980b9896a1d3a005c00b013e32cc067818b01fe030c0b180b901d211e4065839f237a16dc7cf86e70d4e00cc06484ce8187027c0058cb3019e062c07f80032ada027c0058cb3019e062c05cd4bf1855002e3a7800300161624659400b896a0b4433880030016027c1d480b901861ca40af823d1f3e22ea061c0b114e6231a05cc18b01fe0c42058c1730b3e406204fc0030b11002ea3d80030b121a7c35682d10ce21a4c12695991faa35d480f8fbd1e6240648048137042a333c06e84090076002c8924093872e421203bc6f7054501660638bda80530d6408c4003800602c40c38029030900de04194ba80534184a1086d1246603ca001c0031966216c04981650ac2157c014836d07660ea401b92370e9e18cc33986cb0da6560c23593b300b222fca4f809f069101666868c552826259430b80c3003a320434a84fa806f024c001802906da1d3c01b8cb30ac22efc1d48cbf10b60d841ac835f29d2185c0618059061e3b64ac791a329020e145b54037875234341b6885b18aa0ea41d98cb30ac20d841ac835f006e01660b0811919aa062c31089e9018606f438a81a2806f48cc33a80770d961b4ca0980b90692022c196949704e2124c1f3909c805300dc014800319661584049872700b202c433983a7039902c6049874e810b28f41c58aee80b30eb491b897d254206e201bc3b90742000c014885b01260ee41c99237196615840a9874f28ee18cc33986cb0da6560c235817328260f149d989650c2e030c01b8617018602c465f85d3110622143d5878900b207a41a2811b08a6068404292eb03ce070a02cc6db108a0ce454d8a8d09ca2b5201bc30f006e563c33283768053000c01483ad1966158442d80930e9e)) (q (ReplayFast.packedGroup 6 0x5fc13a85cb1f22171c2f881750dca04bc34180e50c6a0aac02583b907261b1c3d88a3b116228dc4e6412f8c86171c31d864d02fe09d42e58f9102ea0c7c20880f507520b4c155812f0cf60cd415383591a1e002c0d58cbc85a7172c7c8835905a632d41078cb085a70b4c1078d011a0e34142c6800a85a733643ca800a85571b043c3800100761d7c36d915b20c61b74897877a80cb193431d827100020f143cd4039823e1b5c372806500722dcc0c7c3b5075e0d0a01cc18f0e92047c032818f16e600543b885cb2496078491d857d278a171c30b943918ea1e8c0c0869f07f21f543cc87a507062b2c18291d519d24b6c13d8038831f019408f86430c76063c3a78c8504f10a1637285cb0fce07920c7c065023e07ec2ee863b0c86063c35a8001078a0a14a8385c8850b05dc62441fb823e1d3a0c8c7850301063e08f80650167107492589be80cb047c32686e50c76172c462806502e205f413a80b30afa15dc1da832703ca4ffc59780cd07f21e241d78749165235c463f8ce9195e07ec6a2853b04a21f5a059c64d0c7609d40d486e50b8e172c1da832703ca4ffc59780b307f21e2407c849b0b262074819913714762c6459640f98c8618ec65140b38b96193431d82750dca0c9c0f2863527fe00041e2864b0b8e004c23787c9075e02cc1cc8a3b15e21c0457640b398e2336c65088f51a25019600086e50b8e172c059877100ca0c9c0f293ff0e92185c4024065816615f43b886a7000200ec36b86430c9a1b942e385cb019a1db40c7847b07ee03d41d4848100ca0aac07c80a929e22ff4430875709fa1f842a98d37032e314a0c7c0b30ee215dc2be811f0dae1b8c1d480f90b12063c37085f8831f190c36b864d0dca171c2e582ab07560c8a07cc353030103362e391868167047c00083c50e9e02cc0bb9507078502ce31d864301f2047c059874f0d6a11ec1fb8001078a1b941938a070d4e172c0c084610772063c98081e508d64ffc06680a91412000401d83c50b8e0cec56c942d13720b4c590418f823e02cc3a781810c76190c07c86b508c215fc597847b07ee1a4c3728327140e1a9c12690c7065a0ca424090f30b0e063c000803b078a4f5c63440b381f2047c00083c50c861934372863b0b8e172c0c881770aba1e1413a843f09021db419583f90f120ea4a8382ab29e202cc1b78b290ed60e2c1c1419187520a14240819086a74c040c8c001078a064469e4285823e18ec32180f91945063e66384d90ea103e6353811f00020f1437280130f0a063c19393cd27fe019459780f927f61e541288c68831f0d640c0811f118a0ea4009864d0c764f34138818f2602018c2ba86b10b11063e326863b04e2063c005918b03230a140c881971889047e2d785ab036e15e4360858b0002171c401881102ea047c8ef83b306a6330c612869f1932334422490eb011e115c12687f086a71a0c8ef86c10b161b9405481af0f1a166c1d6915b0fa234bc1a990eb01ca4eb450487830416202c36d4353849a4f243bd82f9184630c41b4838c845f1a7c00083c521ba19ec3de894b06a5047e40888c502ea200c2bc857b0b164684301811f184a32ec64c8a85196a08bc65c411f8d06193431d82750eca1b040d7878d22b6047c3cf952313621b6c0258c2919d608a464e479f8d0618ec32186b50c9a09d43b286c10b8e172c9d681e5140e168c40c86db06de2ca43cf83871139180e31d91a10c9a09d42c58001078a0c6c1fc89fd17de166c30186a52759180e31d86430d6a1d9430188198d8204bc2d186db060a2742408c8030dca20448ef83b3064e47049e4859b0e9a1f043ea48118c9a1b9431d85cb04ea4684408832703ca166c3e087c2902318ec32191a10d6a193413a876d0faa166c3e0480b8002012c67d8ced19a6275c67b480380021b942e385cb02fe200c35792dd06561d341d993ff100b2ca46b884ef18fd200e2bc859b0b16468440180d5a6020352401c76502fe1a9c0bb86c1000200ec326863b049a02d41388cef001e200ca09827b00ca458c37a804b19d5200e3b286a70d82000401d806527d2458a3f3c76d064d063e65d8c9f031e313a3eec001007602a48b147d5853600041e285c721ba1ef4699845717411cde6ac87368fa71f0469747cb88920da451847c980022c041e58b268f871b9419393c9053600041e28d0118da336461790dd04a634423e0c0011af230ec4aa8ce68f7b000466c85cd1a65082e1058219041a33b2105cd23041633ea1a9c0011a6630bc64f840306a5047e0008d27185e047c64f40b7816e05dc3e440b3987e31fc6748cfb0166095498d923c8f63171c48a88fd1dde240a3d6c001007633245b48d1c8f3f1b9407283f9275a1e243cf86950b451e961288255184d17262e585c90afe21040c047a3a6022b2a3ccc131025631823bcc131026e31aa089d417031a4eb4646858d191d03e63608001007602a49f294170f2a03e4089877d0ef21e643d1821128291e8e535875e8f3b0644a0b479b996241a487483828f2f01440278a088d3f2d8c34f80008f2b338c2c68ce08f1300046178cd911e634ca1e1c64b0b9617242bf855d078621023c3c0a9196a036461247858aba05dc14d477b800250249fe8ca48dbb507461243ab8dba1b3c1d585888edb172c98247658152330c0708cb48e6f00044a183cb12d5) (q (ReplayFast.packedGroup 6 0x21c2032c0010806001c01d83c5180e33941e682130fb1018e00380170315006e0008007217a35dc201803b024e05240a7814318f2347464880f7043216ea009c001078a001c0098a711ad213bc63c93bb1782006c6314013800e002c0098b2f27a2000436b86e30c7635a46b9847b00c6019429384ef01f60f2c63c8bc901e6147a032c007001635a400080fb0796304c91c88c317c9018e003800b0b8e2cbc9e88cc91ad235cc23d8d57009a04e40548001080600ec36b86e30072115c14686b309de03ec28f8d0918f2184c10b93ad19ca0be418d87ac8027004c0038d768027004c005800727a22cba030c7810c5e01540298051000e171c6bb8cf91aae11c431c40398b8e115c5d091a3174d002e003800b0b4235ca005c74d000e002c2d28d728017001c2e386171aee33246b4813900021004004858b078a2b4418280391922002c02483d90fba17ec10685df181100e600393ad05f202a42c583df1a3a4f6c1ab400b800e171c30b8d770dae1b8c28f8471179900260308007800e01d40318279000e00e4003878100c618bc02a805300e61934372863b0b8e172c004817b02fa05c41c083b704ea078419583f90f121e9400588b3265e4bb2031c00700e201d4004854b000e018c01cc00900721e042bb858880c7002400380390e9e018c4fc855c80c71e5c00340398c5e015402886d70dc6171c39a89fb1ab225ec4b5896f0bea35e2004c00700aa014436b86e30af2166c39a88630e6d001e2e38039000e00240bf80630ee243ac35787d280c7002408f8065000e05fc03140658d661d3a004c00702f600243b880070072047c032857d02fe05d446280a70e92172c04681e101125352053c78700020f14321863b0b961ad492782d3065a07848508205249635b434189b50db502361fc8d2f03f635e2032c0cd001300240038039023e1b5c371864d0c76172c0ba827500c60e94032808d063607948508115014e11f428c94bf261d0236326863b04ea1f4a032c0090026018e37286cf0dc600e436b800702ea15ac08f829b0afd00260bf800780120edc00340098072193431d800904ea018c14283f90f821e22031c64d0c76002413a800700721b942e58f910656004c1da829b18f6342c6738d1f18760194129400982fa001e0048039000e018c04691c116c61f4a046c3b3000d01960008d63089230ea031c6430c9604840f8822a8013001c01c811f00121acc003811f007200243a4811f0072001c0bb806300121b9436786e30dae15ac325857f165e02dc6b6808d116d00262e592dd00121b9419583b327fe2ca46bc4063823e1b9436786e300721b5c0bb856b0ee2193400385cb25ba20c42bf4009a25204846b68b2e800f000401d864d0c76018c06a82750f0e0a1403283f90f121e941c180090806019c07c85cd0d26309c63282c102621ebc00393d680131e940008ce918fe30fc96d820f001204c41e4897e81ab00e408f86d70dc6193437286cf02ee15ac06a810f0509035637286cf0dc600e436b81770ad6018c08f86430c76035435a84610e9215fa06ac64d0c7609c401c86430c9603549998461081a4c0424c40d58c9a18ec1388039023e1d3c2be80d480c700e42e38617002603d43a486e50b96193431d82751f220cac2e386170d26000401d80630f864ffc31a83b9072633346858d630a861ec43bc83ff27ad043e3b891110afd03d62e386170e92004c37286cf0dc600e436b81770ad6047c2bf8b2f016e2aa46b640638b8e0c7c20893ec807300e41db803900c6047c35980f521d61dc43a740f580c604bc07a86e501ca05d49d68c4881eb04bc01c8063024240ec8e086b3075a4ffc5948cd11a8a12040cb8c5e80c700e41db8039023e1b942e388c501ea1dc487586af025e03943a48063275a0a4a031c6e501ca00041e291bb27fe018c594869f0faa359c6918ce918fe30fc05487790422112412b800910e103d64628039023e00041e2812f23be03d40bf8175173e043c98390eb022e191c167857f014e00041e285870916150420f410f80020f1408f8039118a04bc07a8b9f02ea05fc8ef810f12661502087cb630d3e1b94072810f1a6612dc117410f8226002a07ad1df0322018e81d83ad02ee03d45b986e30dca043c0318a0881eb47049ff8001078a2cbc07a906323160da43ce906915d904be1d9803881eb505c64c4039823e00e407a817f02ea15f40bd82ab025e120405380fd141104be462863b0f0e1dc4000803b078a190c2e586b505a60cb40f090a103ca492c17c81150d0604bc0538b2f27d6418c36e80f909160954194835119f90cb631d86430d6a1b941fc87d501ca1e949d680f90b450b4e31d86430d6a000418d83f90faa1e941d480f91a8a359c61f87cb195d0aae06680f483f71e9407c412f8c76190c35a8cd11972331c542856081eb00e40bd80f481f3171c1c191a314f629e207ac039023e190c31d80f5280e32143a740f5807205fc3c3864d0c7609d40ba88c5023e172c09780f908f60fdc07a86830e9e1a4c0fd81e5022a120405341fb8c9a18ec13a800100760f141fc86350f121e941c19125009a2f7a07ac11f007205fc4628175025e03e423d83f70f0e193431d8275000200ec18d80f500ca0fe45f787890f4a07ec34982c1224a1ebc09c915b194e08a461b412f8b8e185c356864d0c76) (ReplayFast.packedGroup 6 0x1ff443a90e5105a135433386f707964b0c8628423291e4b042788213080e2032089d4bf00c103d6146870f01ea15ec2bb8b2f0e92044c8938881110a20ac1698b9304e62e32089c52709a61c3c187895b12ae2e44378830281eb1d2407a895d02260c1457e41138e9203d45d085bf12ba0a34089852909a61c3c3a58b2f0cca06a491488210b2103d61468113135e2204415902101ea115a18cc68d2bc1044e146874912c20c3c5d1830502262d04af2837b22162e4c8998aae860b01843a593270cca0ebca5f80308227134c3878aff120a2204089430385a60a5c0d288670c5a5112169c52704e90a7e3f7805507210a6695e8b9711010a3614682990e962e2214cc29f170a19f432d82d305322cd41cc800706e6290c552950917062e1c3868ade85a70b4c59a8299970e1c1c14c42d3853e2e1432d8399070e2bd41738b81170e0aae38380b1276d0a7e3a6828c85330a344a18893241a2df2146c299051a1d245c2428d970e2dfc4d7888110561c1c5c0828d24f90a6614c8af517120a6c59a947b14860deca618aa485370e6408ec3870d9a0474436905285332e2414c8aa5253a21fc437922317010a669348b3507320b9c1ac8061074252fc1318b83170e43f42f38b80852f1354229429386b220d40304285a26e3b62141c707257a09e6970916a84eb205c3ad8809228644ac2c8426d86b21912129c70f2292136c529409b8e2a026a05dc4b30c8215e4a88936101760a7a021c283008507ae376938e821f1b4c1a0410982a63be205bc7cf056a00ca059c6670cc22e32047cff71fda13bc737405f8ae215e42bd80b300be166c2d78bf10cfa2e545f986f1021202dc44188810a4220ec415808f16ba1c5c0878ac70742094c8528bec821f1c5c41587070cba19f44d389a304a62fb42fb884f2aaa4e7caa681eb0a7e4be438e83fb01c213444e187ea811f2fcc3788bf1172a197438b92b3073a091c1248bf71026129c5f6808f0a3102de38390d5016e0e645ae41099776134c29491af17cd02de38392a306f62b1a02fc0b30ae215e402f8b910cce479c4369033016e0c3a02fc0b30b5e166c2b886f716a621b48198873105621d4290867d1356043c02f839307322d6c5a2871704a628ec2fb81090dce14fa087c6f716a621b481989ab10e620ac1bd92b32216091c124815f0066017c1cd8ab30e2e043c40994ee80bf2d4c436903313564edc02f8bb904a62faa059c57b0af202cc13684d504ea56d45a1427589aa56d488c8b79102e22144d78b7a84db48e426a95b504af480c5a040b38af215ec12b80b3175e13545d889af10fe43d42a840b384ae15ec88c8817110a4a7489b80b3135e0dec57042578af248e426a90c3240621fc94e837b155d094e346921b27120fc43b484e30f9d08be33e956680030004303422b8002182a108c0010bf9083e00085ea80470004011420d80020c62105c0011925081e0008cac80db000403640a38002028a102c0011381041e000810683f7000413641f5800216da04cc00101310406000810083e3000419741b980020a5a0cec001118106460008d3a82fb000445d41798002521a0a6c001298d050e00094908273000414c413380024aea097c001215d049e000865482430004374411f86c60d9425c4117846e46ca08ac669084d044e1cc90d4821f0c5c95188ff15862b1456087412a9a0dd41c9834b03d21c5c8b640a9935e4a7489b80a915890426318837481f3217431640f58d1a0c0a079c67d0d02305a077c2ef208a43245e940db800242a408340d5a3ce0e6c8688346819b0e641cd8aa0816f1c1c9518ac31a0644dc1cc8be907462d62059cc1907462b8a054c3a317d5029e91f8f2c812b4cac51d408f82463e7c44d408d842e4722044d531061d019e53a8e4280cb1c1c38f406380c606e4769819d1c01018e0dc8f1c80c30d640e6403b92c613ea01cc6850855006e0278094802f14c449740158dce2292009c6d90211003e86c91270d6e109435f95270a9d002e25183e080132d1c4a340078cd20daa000c00100ea01c4009854b00c200060098009000e230c000800b029a190c31d854b076e3212000c007016635dc0058001078a192c31d800f02f211cc61c80ef007211246af400f800e35dc103800b029a00041e28c792476492c2a585410982106427e8d5715a2357c01c8305093a127c0078be3061e04cc3bb40098016001c00083c5002a29c40bc8008802b001c4618d690026002c31d86cf002a35dc004816d02f21cf4654801b0d260edc0038c391a5a342403380168037171c01c830506de03ec91c8be4802b001c6b4800b0002171c30b8693001205b40bc8ca91872023c00d8d5f0892036ca2587730fee005200dc0071a5a171c30b869302422ddc6848205002f03640fa4015800210042544013836e002e0038cc90026002c030801509fa27ea00ac62f00aa31d4028801500a6011400380010076324467c8d571aee04ac10683bb0bb20f8c3ab4013800e33240548013001600041e285412476492c27e90bd0036022c26084191aae357c6b9804d07762dcc648812b001e2b4400b400f809a00040038d77080600ec224855318721f843ab8219042e084c0078d1d1a121e4c67240178002001c6bb8403199202a4321863b0b9600e435a806503c2005c031824d0d3a30e418d90bb0416))))) (q (q (q (ReplayFast.packedGroup 6 0x34453415b801a22820abc00d05c1045600684c68213003443e40b9801a216a04fc00d1081022e006883c80eb003441c4073801a204a038c00d059d01be00687ec80ab00343f24053801a1f1a019c00d00650146006808a809f3fdc2c68ff2808b197c18e401f8cfa307a006c01f036e003402780510b5e16946154041a26e22143ad9066804b26ac14240218cb2075a00fcb2f003e0da401080250e1e003424d80411342483450689770e920c3a020c00d093601dc269870f0b1e25dc40e81a513521d244cc4025803e003424d897b12ce1354383802398ae163a010c01f165e0da4006849b004225ec03b89830e9225cc4ef896a80431c3c00f8b2f06d2003424d8021004619b42c78045103a1a1481987430726014c473807711c5008e01080b900190086006802108fe1c9c037802500ea1d242bb84cf07a619ccad289dd090e008a010c01f165e0da4038800d057a013c02880a71d8238c41d7819f1fed007e006810900aa014400f89f70a35007e00f83af0081007e2c2801f004216a491040218b0a1d3c00684b5003f161400684770cda045400f80210b0e05ac39487490aba01c4037804f00a201cc03a809f0415045600681090b0e01c402a805100ea152c279811513f248843a74115801a013c028866d0e920ca2084c5b50b4a09ca022d0750e7d01061da8962801b0114020800d1255014e029804f09cd003602280410e560154027800d177a4c32022c04118ba011408a874f02ae1c1c1ce804f05da239c1cd806f00aa013c98684ed084210dc1bf81091351055e4a08055009e0d9424389f511ce44dc43f90f5209e055c006855b2619055e43589a8822b1d2408a412d935e1c1c13c411580820454096815702b60aa44a6867d074d0aa607d89de82b701c4037807300ea26148aa9589128904b64de811512ba04b42bb89990a6245cc4e9412d937a0154027812d0b321cf2096c9d300e601d4310805500a61b2c2f687b913cd04560128075022901160228a0d061e01041e7804102ae04b44d084c513b1055e2bb800c825b009403a8961022b488421692d8808b1d245064041808201143a5874d14090116020836b18ba161403983730bae01d4349861f008244dc440882b110620ec29085a1109e55542fb8045273e1964810896a808b0154029804f05620aa4022811505021d2c4734115809e01446ef85011c6501163a58982808331741b99137110220ac441883b0a421c342eb85a70b42162c02a8053008a013c028807300ea0454349865b0c3e160c2c281570dda213caa685f7273e04b438e82b113aa0aa40ad83fb119e222c21e804082b71bb4415870d0bee1c74aa68681057613fc17d850103763a620abd13710fe430c4d0411598ba0dcc89b81150b0616144b9896713f243644a1411598ba0dcc34081150bc2160c3a68998822b31742c18373022a108489b887f00aa013c98690c31331045662e8373226e21fc87a88810e1a17042d3858b00aa013c08a895d12c24c343768653128a2224022804f00a2136c9ce815306c6056c0ae815712e20f7425287f3123a4a443aa82df24c623c208ac055009e27e497f8a491172045446f437398ba0dcc02a80530d1a52ca1b9c9ed0b062654383874b241a27d21b5c74b14190da607d852712f502b632c80ac86cb0154029868729650d8e02a804f00a217121a9c4370ac605c445e4351830e41c40c543478e0e4e149db4253863628ea0fac00510be04820e8cb7916620e1454041318dfe55ca055c685206d002e0058a2d06a651ec578400b80160c3c1a98af106a22c54055890f0e922ccc33481f515221a14190910e80170d4c5788351162a002c441836311ad002e1a88b15068e0f3c1a98af1164a131457f84d5120216fc33e865f049a242448680ab121e20ec0e881f5152208cc14e88430be217cc302842916564ad4584826b13561c3c12984531102002c09887fd14150746592867d06a62bc4055890f0d364be456d85f303a22caa1a3c35315e20d1c43f886f0e961edc59941d1873e07448de436387361d721abc815110616c42a7435386a21e2c58a435186ae0f3c2b8836306ae0f3c3a6830f06a22ccc1a98aff0762479a1a9c36506ae0f3c1a88b332742054c0b38af10732427c1a98a2c86cb0d5c2c183ce86af0d9457f83511666479c43987fd06d2161c1ab8b0886d30d44599836515fe162c8f3886d20664a7489b834715222cac578910d07420e6422e43658aea0d44599905b0b16243c5849217035219921a8c749061e243c4578af10aee02ac1a8873c86c7416c58443518da20d441cc850286a702ac2b6843106a6576c05e83c12a290d4e21895752bfd0d46375886d06a215d439c8aff235a2cca1a8d199079e10dc40e87f90156243c82d856916120d441a98aff06af46e45924353a642126c135904b0cc90d46487816f0cc90d1e94e913715220e8c595405f80be16f206ec13701ba10f2197c21504321a62050d10d0141091638b9145040218643478a8b048a0fbc38988a902464ae2106c8fb04190cb6202813b0ec1099e1378ab504cd08b611687b4863b08cc1598708813f178c04f837906390cae03682e711b90ca62bf85e2863717dc2f98b6c860b0c14485838b070e28d2182cb5d14ce0e1458b42598cd246fc3d4825885a7001445092b284e701448c9421390e6) (ReplayFast.packedGroup 6 0x2a3201bc0df0cfa00dc39f887f21ea4a9c1bd80df0cfa00dc39f888310761eac11e403781be1c1401b831706f602a4a3d90c9158a220c532839b008900de1bd870f0d7a19f4349947b22164acc60e8153046218dc86581e505fa00dc1cd8ab885fb1c341b3839b111900de87d92b507e247b401b84b109d90a1e5da92b517c1037e3a480de83cb2abc1cd8137864218da06fc3810b160c3c38386f10a62079426a84c90eee0a5c0d2802305b60d2c09b87f910ba037c908845109e213d48b583ff02220bfc10c8327120e2a3c523915283cb0e0418785310de2162c0158a63073a0dec06d8f9f15862c4c0f2868507362f8c2af828303a6468c1a58f5d1eb63b649d485110b11058e124816306fd09c6383947b21921aac1438c1d04e2180402b884b10560bf2143d47b21921aac1388707050e219417ed27d0e9603ea143d47b21921aac13886010dde307495986530c8208c433e882d10762fe42e792f908820f1424d8719186509c660e8707157e0e0c1cd92a30566220c620882d0bee09c438a831c84e32984588831117c108f633e8ac525660e6c118823d09d22994143829d17ca07a42f885f301362faa081c5c307321cea068c0d1153e040c1388a3a8207034454f87491546040c89b40d183d62a640688a95154214ac4ef8a9a84e3034454a8aa104e213dc44042718e922a8c343871501a22a54550870b0e7e188c1e3422b96be044403041eb8e9a2a7c3a58aa30cb62a840688a950a521c2c0f58601153508a61ae805081a303445518749045103e6377870709aa0a5c8b981a501f2008a114c22901a21d2c551422995422a7c54c82290bee04b2114ca9915422a7c27e954b0be204b2068caa10e0e03449068a9681a30344081c87f10de488c54d40d191ca29b203ac1030fd101be2b9806f20b615cc319906105be1b2c36983b504460d0a037c57320b60ebc16f402b85fa52340378675264a0e4403a817f073e1c941ac80f50e2e0dcc039802b05860eb44e2822b014209da037c0d105fa19d4992807502ea42040bf857b2b8e01bc597925104521274407827111b60e5c56a40d180de19f432e82fd0cea4c942bd95c70d261bec1e58b2f093a25dc1b186a501a2072c1eb85f1125a135a1cfc23b1e1901d603082fc805700ac01380b500e90e4617e89e305fa19d499281dd02fe0b3413742fda8f60232114c01717c9063ea8d8186813f0e645ed408d831e027c0468b5b0702135403782711682494c066872d0c6e205c0a9854f084208a2138c4c516d9023604f800b031e1d2c3c5808c845301bc33e857d017a483c0c3849b03524b4a046cb2f05ba01bc33a824d07322f6c441887f209e02345c9857d017a48849298be5158a16fc32c90852526054c21081870312483c23981b1036a104c3518050811b0e645ed887f209e220c41d90e50dfe267c4cd82dd0cfa12749b5930b12ee12f496985f1042e2ee4299852f035a02343b19027210a1dbc11492b5089a2fac2758376831f15dc47486d30da21b2c3a5818f0cea01bc04f857711d21b44375838100160bf41b5849d0cb21a4c13883cb01a225dc51d88e5169d09c624e8659001619f41cc8745110621fc416883b209e1a6c15884370ad2054c8d98231110e09c217ec67d16da0e6416e874510fe413c17e8ba3093a25dc82d8bc885fb494c91589f315a9027e0378381002e1c1c17e874b070203ec04f857700de48dcaca849b05be06a482e436ba0b603d217ec39f07221c1c037874b070226bc17e8017025a22042f885f71056248c1a583a50afa02f4910925316aa2afc36586d305ba17fc0a9836a874b2e3c07a439f87221d2c07d806f13be2c3a1c8c3910f1601bc3a580fb13be2bb21c8c4d50de21c1c037867d0e9603ec1c6c8ed09922204362922880df01bc1c0c74b165d089610d8224855b0ab4137821b067d09de84e85ad04ed0cde1738005297e041c19b832686f3162428b930c80df1d24037435b86b6077446a43758e4a01b4ac581cc86e71c5c03643698b1603ec46d8527177101ee2c5807a80df162c1b4806f291a15f405e922128f61b2c36886d30dd60c3c9298373031f48ac0b0905b05be4e4c0c7437398aa162c5898b59158603ec38382dd0d0a17fc2af815306960dae0c38189075e4df2037c30f0b1603ec1b4806f17c609e42bb8b6b0732416c2a082df075e3fd2037c36900de2e4404fd5bd01e901be187858b01f60da403787070c121ee42f88ed90d1a4ad438a9201176d01be18786750aee18243dc85f11db2159c34684370fde08ec03783ed013d0da6187947b06d252349298c550f16162c07d84d515de2dac38387430b7e0f9a1b4c58b061e03eca3d84d506d21c1c3bb88db08a60d2c1c98c55035257aa1b4d5b5167d0d961ac89c5067e1c5ca5f40078732001a1b1c6010e0e0b9c2f289ae86531d340fa426d86f6036e00287292566442c1ce82d306ba091c06d826c85f7161405042ed98ee3c0c06c8d9083eb166c2d785b30b56017a006c00d03e9017e006805e848b003412242d3801a0b4a05bc00d016d047e006811e85c3003458e42df801a1992001c00d00050b3e0068d14814700340514015801a005215ec00d29d905a600681688577003444f42a9801a1e3a142c00d09950676006819c84f30034457417d801a05f2139c00d1169082e00688a883af)) (q (ReplayFast.packedGroup 6 0x14c0a289e10005014e004823f0ca2076c0ee81750afe014c4cb8594841f077425f84bb045107361498061022619c413281732826083a0a4c333297e07320a2c145029107b6178955883d70d0449441d7861a30820d9c72f10da40cc4d5887510761bf494e913707262ae41c78bce834b051c0c5417b82f605b42b4404d8e0e0e02024c04d0092141a054c15d131621b45a986b90d7602a20c8c2330f4e110c12e418985ba0e641b84143a06649143b340098e96002204ac5f10bee025209cc5f10bee4cac514412d813628ea04ac09503d50456a2683d103fa020c0f640f98e1e134c07c410b86f64acc88590c91f3e194c124815f056a00cc1f5849881f31bfc8ed40f58732057417540df886a00ca066c5130689027e1ac82e70e2a0e84a9b40918dce0bc408581d680e319dc05e8187031206c41db81b500e23ae45b08473082601440ee9424811b1c5c0c8406f86b6017e0d98677017a04541cf82bc8047504c14882c5004500ae2318455017a04e416c4025a3aa061a011c143260100863a6805e802f1a4c02f400984f21d240128021002e2bbc00489af110220ac012870701f649f4576401780421d2459780170012008c49a893116d603ec07c4023802e002433e8022804300243838b2f0702005e0128009165e1c1c07d8017011a00ac1cc8283257a17c444087fd1056248c04887491db24cac04f857700422c8c066806f15f903368dc905b160d00860048399257a22043fe8883105a325c50c8383004221a4526409f9626325c53140918e9200242fa86810bae4f74081838280571d245978009004a03ec00b802b052e4af4441882d011a2bbc51e8b5916d609a40378b3e805702440158a3a8123002489b888110560c1c3a48b6a805709ec0048707265618642f883d922d621743fa85370e9222b200bc017001203ec5978707224e04b44ef8881100e20ac491834b005600242fb85f1050e15dc037836a8057002407d870709fa134c28280f50622046c91082df075e069a00bcb2f002e0022012cb2f00120d64015802501221c5c06680fb0de2005ca468b37013e1fec1ba40cd81f60162048c009291a005c07a402580560d640e68111291a1d240048b2f0e0e00941c086a503960d640e681110e9200245c880fb06422f8a015c02b0d4a0d640e681b90aee428416f83af06c9009607d802500b22d340dc8b58804b1c1c5af87f9100240cc3fa88670e7e009483d916b0cf21c548ff40598de21c1c26484d50eee0b6c0d2834b064e1fe4aa2402381f6007a010c68500121c1c1cb82370e8221fc830904f02a646ca00fc6f30e0e13541c64009801215dc82d874b079e00ac00f8749061e296466f80090056007c3a5806f149d007e004857720b609e40118749061e1d2c1e7802101ea197c00f82b319be2ae200fc49d0cfa4c2c00f88470e1e0d2481987e91571008e010837b074209343a4830f0cfa00243a583cf0e4a008c081800b06ba00c40dc833680472d045b6802326d6212c3ef90c4804717c418d8094804300243a5806e8013008400483990755002601580210046016418a8009073228fa004c02b0e920c3c010839300461c942be948d00160e645b681d3019a1a4406f80091476185c18d8f7480b31d24187867d00421d2c1e7865d093a10941ab90e51076113c9b5930b042e0164048827d049e4dfa02cc42506ae197433e95290d7a43b2010c0230e920c3c010805907562e4c015948d14ca002c5f28385127a28dc36483a480b300ac3a4830f17b6220c416805918962d04a4688c880b31d2c1e78749061e312c5a080590afa13f491781a905bd01662f88b4f256a094a010c8db0e920c3c3a583cf093a19745ed8059110622142f8883b0eb6163c1b492b517d600845f243ab80462d6a1d2c5f109ad0e46030800a82fb1ca40be82490065087e10f821b01c905260a48002870313540d2885d0ff21bc407d877722d6132427a821905ba0b9499d437f90e6220481f43738ff21ff48198873207d0a9e17895ee854b0a94a0882a6861b2eb47a5830d1f850d4672e8e550502371a06cc03501b10ad604e95cb056a00ca0a3c1472a490aa6337846e801b0dcc3a6814900aa105416a82a905ae130416883b70a821a8435484912062262498684350a1e142404c8439001a0d421b9c74906e605240bf8055082a541a1b9c74d0a8205d449943638cde5642027c04f1e390d06376888110fe20ac43792490c590caea5f92a10301014e2ac805283e702ac4408859100e066428240f781ee07ca190c82f2585083610681cc863b1c5c19543118afa03d2183c6ef130d0906378890081b3036412042ff98160602107c20f0a790bf616582fc84f309e401142039f3e0dec10142fd87d216b214bc39907360342138c3070bb5043e365810e80e302f4137847510f6104c038423da97e0dcc9d64227a2b620da076c45f082603b4a56420d882e2354106822728a5048638a82f3024102c632c80b083cb1ca40a18249048e01cc25a866f27660fac28b90312a0e00cc0bf8177095504be0b8910a81bf4cac38a94e904c64434a7e8625025e0492054d28f23fa1f32022c33f006f42a41a040238702037c355803700460dec13880de8047162c07d86f10e0e19f426a88ed0992008c14b812d13be220c440887f0d8a0b6c34a87ab21ea48a490890290bd2) (ReplayFast.packedGroup 6 0xa3e1478b2e851300ec13183f2804b504c012421f8262215a0f0c1b1036a0142038c57900e1070617381b70d4a271402d81c1043e078212ec68d04c9063e3db8afc80b719dc05e805b031d08260b3825280230824008425b895e279212cc11f07a5091e0738295043a02843ed422f8d4a0d64323857900de42841738bf502260d1436c8b56844f05241a2400380061a920f1c6f706e613d20e7cb5f0f7653da0d9c6c30d7e20fa0c9d47b007b026c50d867f06e200f4274839b2acd00f604d83710cb6286caf28a3f072a00f400586f70372017c387927883230ca41e140a99dd63a6c0c98e048137026c054411f87160e141ae409b8736064402f80ab10fe21bc04d89912986002c136811e813708cc15986930736064402f865f0e1e310485c81e90be2026c1b741918cfe06440d9835d0206002c0dc825b064d06ce1cd82330cfe0acc32f92b3221619243298249048e057c019929d11061eac41d82890d36030424d92ae83230e6c4c881b300160e2c0c841b383720b4c1178b5a832308cc33f82b30cbe415437c887910ea133412c87a70f5620ec35e870d039e0974144829d0d3606440f140a98cbe1a4c16c867d015203441ce80db00160e2c37c83c30366084e2c2810a815302a416c41e3a8c6089c307411f8cbe40bc1ae40a98cfa001a02fc36901522d3c02f8e1f1791017e0548b4f06d20e1c1c4805f001502a6136800b06d251ec1bd8a5929862ae202fca5906d2078c18780a9079e07d408f82cd0766191c02f828d179223540e58bfe823f0f3c1b486f712f225d45a98875179220b4872811f1d720bb414690c50796084c34a8bb91f5a160ca6b83d4823f0da437b8b5310ea43945e4849b023e0e8c323806f051902a618783690cb640bc43a90e505460bdc24d8bc907460a34929936722262ae40e58b4f226a0f14aed80a917710bde1b4865b205e21d487282f717920bb6176828d07470f2c5ff844d0396565a176c0bd22224d9c01f81cb05d90bde1b4849d051a19dc05e93672b22072c5e482ed878a44d2151c369061e196c817887510760ac41618ab90cfe1a6c985849b051a48dc1768bb884bf165c5a941e394b20a8c52c82d10ce20da45e481e304be02f42f8828d0d6a2ffc0e5949684bf078c12f80bd05190a8e5e4849b06d20a8c43a90e505ee12d414642f787962ffc22681cb0c210bb64369033226e2f3c1b48823253a2d3c1d18ab88547488c1b44257a1ea21bc2b742178dce0bdc2178032842300a40ad41eb9e023a940ca8fa48247190431f863d2656084499f404184ae010414689390d0207ac10b8b410e0e40b4963404183d6085c5a086ed0e0e13f415185f105da28ec34093950cae19a45188123167e0b44344874d0d6a126c02042ed854617c40918b3f05da2d02151c123167e0fa45a041eb82462cfc5a081eb051a0a8c1f4c3e914762cec2df87150e0e134c81088290532217416d839307361fd419c80d087d344dcab88880854707ac1468123167e2d042f882a314760bb638a932b01a20e6c14c42a3968217d459d4041851a010459c41eb84ae161c10b8b4103d606a40db8929167107ae0918b3f042e095c0dc8ae507162d04383891712360a8c1d080d125461d3459c80fb03d601da151c123167e28c41688257042e2d0437689171236008c1dc834b0e9a2ce4468873305da034414b86851e3a157c7d38cf1035610249654257966e135412b82168247085c09184330519048e10b86f716a621b48198875107619f432d8bdb253a0e4c89b80d1048a28ea013c02f004e048c15143e787de1c0a17fc5831f390b2637b82c88013002417f43e580122ef20e8c00903a10c16004830481e700240794089801202221b7c00906dd0a3e004828e83b300240ec43e3801233fa1f0c0091a1d0f7e0048c4c87bb00242ae43d78012119a1e9c00915d10f4600488a280d3002403443cd80124f4a1e4c00912210f1e0048914878700243a743c18012269a1ddc00913450ec600489fe8757002456343a580122b721cfc00915250e3e0048aba871b00244c043758012304a1b8c00915050dae0048bb086d300245eb435d80122dea1adc00918090d5e0048b50869300245794337801224fa199c00912750c9e0048bf2864300245ae431b80122eea18ac00917d90c460048b30861b00245b342eb8012306216cc00915c50b1e0048b9c858b00245ea42c18012304215ec00915c10ad60048b78852700245f842918012305a143c009140509f60048b0a84f3002458b4269801228ba132c0091659094e004857e849f00245d7423f80122ac2116c009172908a60048b00842f00245a1420f80122eaa106c00914a108160048a1c83bb002453341db8012296a0e6c009148106860048a7c828b0024540414180122f9a07ec00915ad038e0048ba480d700245b7402b80123032014c0090c35008e03180eb0046060407e813d297e028403583b901ce00a4aef8365043a1f6a014c29506ca0462011cb7100c603aca09941101c605149808141030a03f409e94bf0052008c163896900560f94a1b4141801210b4194846108d20814247874f07721ad40a0822c828b08e416182a5066a0ee2035c14106b242dc0c0405381c21f8c3d984ad00d60b02001c1db02260d641498645075e0a4c168835900c20734af88b610ca2083c0d0820d0552))) (q (q (ReplayFast.packedGroup 6 0x7d47ed402fa76216f200cc70f05ba0c02006c085070e0e245154005861e006415a800506b600340268292803300341498019026d0016002830f005e1c5c15a870703ea003414981b700620e4c1d083a911960af443f815d0bfe198c87a82db05ba155418884250d4a093c2c280a10b5a445406684448063003414984d5005e0ad400285850732028414890fd10fe0034149815d25061c5c0fa92730aaa0b7421283110382093a017c005004f0e74109401987360dec15e400d800a161c00284df20ae416c27c81530522003415e8019056a0e6487e887f209e06e4188818903a20e84161817704cd0066ae18004801b001426f84f905221c3482b8153254621fc827800d02ce0ad2006c39b000a045c0dc8310800b001415e8685058a1c3c1cd874110fe413c440800d005e0e7419e82b50032054c08b83110d4a16b418c830e8033001415e82c50e1e00340f4802f073a0ad442c80c50182060c19d8331004e0d6c0db868507361d0443f904f21ea220440383b1050e174c29e82150b060a4c26d928f01ea057426e90db05c60b9400c402f804e0d6c0db82c5000a0af41cd870f001a07a4018910b056a216401780c102ba018c2c182928063001415e82c50e1e0e6c013835b001a07a40a9802f056a57943a38292805f1a143a0887f209e060c08b82b1167a0c42013c2c50e1e00340f48005057a009c14995e5056a0f7c466823710b2220443f8807209e00bc18891b3058a1c3c0cc9108805f001415e82c50e1e009c14995e5056a233443f904f11021ff400681e907be018408884d30a4e07cc04986bb1415009e1628527058a001415e86850e1e0c3c476827511090036162870f000a0af400680db00c20ad408888cd09a6022418788810de2564a006c311001a175c00282bd058a0b0401382b5073a51ec959814506de185c5a3839b03a63d7a013c70f119a0b740988880801b0a4438a800d05ce0d6411389c4801b0c4400282bd058a0a4438a800d056a1c3c16e92a31102134c2ce82c0801b0e7417788612215001616283a1000a0c44387800d056a0e64013802f052254240a2920b0b8500be1cc831121fa21fc82785c3028a08e416182a504cd009e00682b5058a00141888201052203cc2e080f8801b44ec162800506220a4c07a837b0569001604f80f3058a0a44388826d056a0e643a088810ffa08ac1874001800200340ba80050aea1d341d683b7004e16240114027804e0004006817f0e9a2cbc35086b3000a19bc165802f02f20d8c36a86df015e0c942fc402f804e00040068175075a0edc2914027801a0eb4a5f93ad027a1a941b282fd00a9003600280010aea1d34350866f05960b5c1d683b7001a1ca47cf810917ba049c124802703020df42328217231207942c44027801a1ca435080050cde0eb47cf8109024e092400082cb05ae2f74359817702be0aa401983bd2619003600280010aea1d3459786a10d6619bc16583ad076e0034a4d80270146193c1bc80ae804f0b2c00280010aea0edc1d682d507661acc350874d001a526c33782d723120f94249802f0a1a0544205400d8aea0604a098459269e0de429140018e9a2cbc35983b3000a19bc16582d7075a0edc16f8c010196000453f8cb3001a061438b802702d60844959400185960b5c002866f0d66300406583b70e9a0b7c35083b3075a0004216932102960de4189803a8003001433786b318020edc3a682df0d420ecc16882cb075a4d1405c8001038a092c0e3810f0119002619083ab060a055413c400580120eb40028f9f0e521acc16882cb05ae0edc5ee80310d421aa404c818702be05f41f582e0806300141d680090e9a094c2c38168801300143a683b72bca0202002c6b30e9a2cbc16882cb05ae0eb41db803f012e526c03383dd00120b7c0068d0d197e0f8438b8005006206e4052837880cf0b2c01f949b0d661d3459782d1076e019c44b800d1965019e3a98252807f0eb41db80230d661d3459782d105ae0edc06182530d12225c01f8187001a1aa403340c38e9a0b4416582d7075a0edc39386a10d5205e404c8009030e156411e85228103094c16f40678186026201fc2d1076e4c0401f40538e0e1c3c02f403f837a061a01ac03f0069013e05c81670a9a09ca01fc11f001500d61e9800a805f05dcac88252805b1a4c1e140118022350c394829680230044011809d28262f74073947b01d202040418f9f208e03bc13690c90c822634261815f00660fb41de803f0706187435a88ab03222ea41cd8a108023008c8ea807f0106504ca4d95cb185a091c16982971d663e9c6d98f1d1fe600440958255005a55b4a92818b0ae248ec0278b2e805b03fc016818b065206442a48693009e06bc0298790805b0bcc016871701420c8a008d1d50102020ca4d95cb013a504c7d38db31fe600d4008956d0372151c0278b2f0ae216f2008cf1d1d6604ac00282f9005e03fc0868121033a019c9b183f302523e147f780110ef90b4e7578fdd032a3c52123d413048e526c8ea957900fe0cac26f83b903e300a40f84247848e504c0c083652759091ea098335048e526c1dc4247866a0604a5f824707710b363498190816f02740828f9f016e4a8403f837b23a90a063df8351061238647bf82811f290a8e0ed8a33070e288214ac35703b60e1413e421785ea085a0adc15b208d) (ReplayFast.packedGroup 6 0x16247fc4037802a00b4000815f073a058c7cf80332566190486482ef242257941dc80370023004406b40378b1200c405791d080430e7419f821d040500560828015027e088c00dc16d073a06dc0b181b5256605c47cf803300e6194c1ce8f9f05de4844136947b002e006c06482cf00a2152c02281f92756430413885d10015006e1f584ec802b0e74a3d837b2566084400a4017a566092432990c922160e4c7cf82ef0042006c1bd803f006e035c00b836106be57940af858900660fac0188493005a02aa01bc04307263e7c95982492216041401983bd006d010e1c9837b004251ec88580151f3e0414959824901bd005600a836d008500de959803f006e5262021c001077100de1c98f9f256609248858105006600fc32990c928f6008400d8729006e57942c483eb092610d4076823d0316116c104403fa5661904864910b0726008400d837b0e5205e48ea95cb077200b4041807f00aa00fc08280b7066a51aca59831e807f4acc1bd802100360e4c88591d51f3e0924177803f2bca057c2c48033247600c201bc08b0a2a1622013c1df29560ee2010d10b06f64e8c1c9815f02e20084085939301e50086af2801b07263e7c95982492216057c0198589086a06d41bd83eb09da104c1da815b021e069c447821b02e209b40b681d700160e6c01b401b836e016400d837b0726008c02180212b96035ca3d80270029010e02183930036035c1bd801080870e4c00d80232876142c0148132807f0e4c008401b804e006a018c71700620c8a00dc3931f3e058c885815f00664acc32990c900b2036c136947b0b4a06dc1bd8015002e006c1f68493007b504c0d2401b836e0e4c1bd805928f6442c00a801706be0ecc06d80b92566054c13695e7028e0e4c0c594130176007401f804e802f0e4c7cf837b0bde0ee200ac36d254202b41dc40138b0610dcabd805917f615c415d91990a4a1b6400a81b7002652fc1b6943b054e005c02181fd052e023a009c1b7002a46642c1857129ae55ec0b084370a4a035c36c86e700260d0ca39801b034900568cc86d90dce160c2b894d72af605940b084370a4a0aec02c87270b1606dc1d683a90742010c08a8015007a52fca1d81250676062c00b94130936033c126823b03920f3406581fb053e281c33c8fc9011a1a6c424886f09420f5c8f38456811b04d428e81bb05021bd201ec583233215c436c86e70576079c1a281ed03fe00f40c59413185500f68cc86d90da215c402c957b0b061c9c0b9810104de005c17f95cb011a1f140538e1b0efe1c6c01e4015829207b4072400d801a05c400a40d781ae123465540f58dda1bcc1a440ef9c3a2f1407740898442022486040f39ff238d40cf8ec281df37d4745409b81360dc2060c4992b96123a031c2390181001603184b30059000600080048007000c00240e982460012073c693031d036e34981f481ab0a6400240cd89ee0012065c69329f9031621d80048187068c00240c1840e0012057cc85000902b6349897c81570a1400240a5906a0012051d4c9000902860ab8004813356840024097829a0012049d49d000902464268004811b1a4c30f40898c2a0012042c68b000901be344800480cf19c40024063896a001202cc74d0009015635a8004809b01340ee8a1301aa2912026d117040a083433f83a6806f0f0c00083b9025e0f0c00083b90362016402a81d72216054c177922d214200dc0264059aa4a285408c4055873e49d4544404d84060d0c112870503ae0132027c04f015a03f455f800f1555013e16c8ac515aa42fc557404d873e2a249ae9264808710b4259844508da504c24a868d207a53fa00fc531003d00fe0218195032e09fc6e6403b8a620162018c4e107cd00360488014800b00142c583c2800b00ec018800d000a42340028b13007e0a6c5ac403f800a51ec9598a630486530c561403b85ce00c4387800d000a09b4187920d16b20e643a188810ffa20ac0e7403180620034002803b176d00360278031009a2d3438784d3007e034459780050dee0e84006887310da201c8198054801b00148f38b3f24a608bc51e800d258901560a1913705b60ce451d404d809a1c3c59781b70ae20e6401f8005023a1d0c43f886f046a479c031957b02c20154037928a80ab2bf402a8aac80c728ac1178a4c809b00fc0188b2f156e0134002838707122c1c52b81b700ab0e841ac95ea809b0e6400286f70e6221b48199077089500fe02a803f06ce0134002839b015621fc4378b2f045e4bfc00682c880ab2cbc01f804d000a0e6c055887f209e15c494d886f086e160c15d91992ade535c08a8153227e01548f38a4c80ab300c57e87591645013601f8031000a01344c88a56809b1a141cd8031165e00143a2887f10de479c97e828c807f00c401f804f169900fe1cd8b2f000a02ac440887f100e20ac43781f523ce0c3cac2853729ee046c1ec834b0b0655bc82c844501221b648b88b3e80632cbc00280310d4a0d645fa826d0396191c0fa803f16b20134531806f17c62ffc5c8404d800a26440038ac30d02027c5f44031800a00c401dc4d5007500fe26a80050077480c1874031965e009c01d803f073200c201fcb2f17ea2d6201dcb2f17ea2c4a018cb2f17ea2cbc0188b9100764bfc531403b85ba29740024031800a0e1c33382612982054c8568ac30742)) (q (ReplayFast.packedGroup 6 0x8c0198011000e494c00d800f005600fc0218049004500ae20d8022800f00ac0268707008600cc33e80230cb626bc4418881107620ac0278007073201740188895113204e434b805700ca0d5407087fe809f010c011802d006601344d788811056220c41d865b002209ec0db80950742015c8838064809b010c01980110cfa008c32d804d000e00ac01a909b10ea21b441d903313562f6c02f8393048a29b2015c0230cb60a845ed8393005501360218011004628fc024c39904bd010e37b80228067008c37b802303aa008c12f8017802e0e6406840318cfa0cbc30683da8057018401886a4804700b4008802306ba0e645ed802b10fe0b6487a904f10d600ca015c02b24a6006c008802306ba00b42dc803380260c9a015c01100460d7404d802b064e155c01a80610d4a0e84018d0a106c900ae009802c804700b4009802b0c02008c0188382805700ac1cc93b710fe413c440882b110620ec0118707059a19f401681b70086012400986f107b60d1c09d9021006609e418d83bb07820d3429a804d02a601c400d865d1a5101368d981170c52015c23c92f8806700b4015839900924edc43f90f5228200ca024c0430056008c01681b704d21bcc16e804900260772024c399276e21fc82788811056220c41d867d251e417c10282310c520e848a28bf70341010e0158399276e008c383804305ce02c41c14043805a004c018c02b07320044166802d036e016c00d85b92b6e0502015c02300220b3433e802d036e0734009805b0086006a011c011005a162c32f802307260e641cd8031135e220c440883b00ae4be4158882b167a0ae4016858b00460e6c0088399006203d4383871d069201941a6833706660f8c1c9832d0f4200aa022cbb3147500ae4d788831076148443f834901ea162c0188065069a197c33e902106ae004c1228045147654acaaa81bf03dd008e32f870700220b3401693b71106220443f883b1056413c37880230056310497c8065068e0a7410a82b9080a01349b48048809b0f1c1e487ea809306dc2c58333066e034406e83a11e3500ae0118011005a17dc2f8802b012a13941cf932b04c900ae2fb85f1276e220c3d5865f04660acc42281e9025a1394132825d0e2a1c22011c6f1276e2204415888310761eac3d3865f0e0e19f401681b70b1600ac33582b3053a211434d828b0be218340f4849b04b60d640308365075a280465b8489063a008a015c02d0de2197c17382ab01fa197c17382ab276e22044158883107606dc1d0809f17ee00aa022c27902060c82021c35d074e0c82020c32704f2325c0ee40398f160eac08b8278805f1c9c36886d909be041a012c29505460e2c1c48ae6804715042da85ab0b4227ac2a38023004a00ba011c3a1004500be0178c2a804715042a3803913d6008c02085a101ad01060098011008229cc04e91d50086103c14440438d2216842d585b5091e46d41df801b175257ac05f40418b4203aa011c54113d650ec2d08022807300e402c854080730b3401c403f80262d6a01ec82b092d00e60a7944f076a1504a5285a107660ea4011943b1472404c4e5869503d500de203801c80674bfc00d4031812a0c32010c82314d9007610c87228037004400d802100b219f402083992ace004c02083990036008400e80590cb60b9c5c982ab1719007601080310082006c00e838705ba00e455780130e0e4834553401d804200740208031150e006c1cb86852acd00c602083990042006c14d80590cfa2f6c0038883110220ec415801b0cb60e8401081b70062027c1ac8a9d05620b0c02b8a4f0bee292a018c65b07421bdc50f800b2a122fdc57d402180820e6401040278002024a010c0210036010408e800b257a21fc437870715f223ac47780e700610086010828d0082006c0dc8823004e2e4a018c077125214c41a040278e0e340c90680b280431c3c020801b0e86047444088850ffa201c3ad86f709a6012459785270866419c9178a0b25120d040888390803b004c57b401b804208a40088041004e0dac00d83a1192e028c106401b806221fc8278011008208fc1cb80210452045c00e8153003500760188881004208a4013836b0022010416e828d003a08fc1cb821f019a083a00ec36b0e0e008411486f3003a0b1c2958031110220ac38e85f10022010416e932b0262083a018c36b0e0e004497d8040804f00740164021803a00b400e82c706d600ec11681b9051a14c4136804107324af4440882b019a083c18380e2803b01641b5801d051a26bc4408807105614dc81083d90be217dc3f7820e803b004400e823f004208a4009804105ba01a403a401d802201041d080590b0a00841148013003a1c5c0348103073208343a28edd058654241338883110229a41b5820f016a148441580730bee1bcc29f402180420dec02080130f1608b2010c23f00b209b40208397002608b426a801d036e0dac03480db0e0e4edc3789283110622042aa883b1056189c17d858518de17dc107401d8d020bec107401ba0ae01a200ac52d00fa3afa008d10b002a00441d98020802300541ce801b00b23e7c136947b036e009c0af816300664acc32090c905de4844af28153002e0ee406d80110b4a1684018803701de007405482e104a2064c1f68485009900de06d803c8037057caf2839d002e00dc0d881710036) (q (ReplayFast.packedGroup 6 0x48bc0f1888106e2201c2c080f08013001c3788001000a0d6400683b9003a0184a5f80150a820b7c0ba8087136e16242ac806d067a1c142ba801b0726044417c8b2f0e860a0c440887f110a120c3fe882b10de1d6c944807916be1c848d6858f0b220ffc1c68722800b001c00a8011003a2cbc00780530482004c002800b04fa0d241e483c7073e134c1cb88cd0d0a0a0c2af88810432201c066853721b609941fe85d9285a060c0698858800b001c0048013001e00740298015002200141ab80d109a61a1439f8881019a28ec2e09228800b001c0048013001e090400e801105ba00141c784d306ee0e9438a83e301a900160048005048200740298015001a2cbc1cb8159119a1a1411b8881110a157c16f87fd0eb60c242ba858f00f213d400d8441088e06ca004c013001e090400e8053002a00342a08011165e0d7402f82d905ba134c46685ff1102201c42a9109031a3312002c013001e090400e80530022001400480170992006416e835c803300740298011165e0e0400f4017803a003c029801100422cba009c00f048200740298011165e005c00d8013003209e4010c00b07020d2200cc0070032003c12080170036004c00e8053002a0044597802106420d5c199833709aa0c0a010c019001e090400b801b002600740298015165e0b741c0831b09a60ddc0a1831510ba47749954013800e004c0504019801e090400b801b24a60074008835d00be09641b884d30031005e00383a104f600740078053002a00342a0801100022cbc00b800b06920e6478c87431f4606b40d58881057e00f200bc007002e10fc042801d00a60054008802306ae134c01086c52452220489b8a3b0e2a48040354023800e00740298b2f05ba0e04010831b0e4e10dc04b8c9703b5008600383a1003a014c00a8b2f09a60ddc0a188270ff2207442e8a0b0e42031418580e903b1005e00e8053002a00441ae805f09a60b742ea8374801f001c00a800d003a000437b800f05be001439385750036014c1bf8667235a20ac93c886d072640cc1dc873f069618ac34284970016005c21b8096802f007402f8011055e0342002c00d003a0014040400f8dee0034008801d001e46b4981801b004a0b7c84685750609003e00386f7002a004400e8b2f10ea21cc4368877105a20ac819875b00a61d0c89b8393001e0e6451d932b01d217c406288c8802b001c00e8b2f00a6004403d828f004e0e64001874319824cba006c00d002a009c07d8022802b001c00a801d001a16241da83af0a8200047f38fd11f763b040cd821501ee05b47394015800e00740068589076a06c42a0800102264a849d680271dc63f9c7e88fbb038639ca006c3b5075e06c400686e700510036003801d001a10dc1d781b1035200440008b2f02f601840138015254248ac00d8591103e2074437903323ce005c89b800f0732011200ac43702f6018401383b5075e06a40088b2f002a15d42c8801b103e2074437903323ce005c89b800f0732098c51d4015800e0ed41d7833f003a003421b817b00c2009c0da854100220004597942102de0594015848b23aa3f9401081f7004a07841fa8fcf1b7e3ee45c5801501b100ae00383b5075e0cfc0308027003a1504000802d04160bc401793ab018e00aa017c007076a0ebc19f81b5036200040318091055a50c404487ef0b5900b600383b5075e0cfc0308027003a150400083430e2a00b4015806700420ab413b402d849a4284063402780220074597802704d500ae1d7801d0a822cbc997859e801b06c41d783b506a60034014c02f28e9009e00e8b2f051e0a6c03d4021800e028a002c00700ce001200ec007003a415c0b284df0b0e10dc037872700420e8406083eb00520672010c0070e2e007426f85870eea1c9c00083b903e2578a00ecb2f00421c1c01383990e8622143ad801d0a72163c2038282803b00ac0108027005a00c438383990e8622043fe8451110a1d6c41588830a4200cc597853122d6248c00e85908067234c47b82b7013e264a018c0210e0e009c1cc874311021ff422880310096011c42c40318d0a00ac0108707165e009c1cc8743110220ac8b58923003a4d2a015c00700421c1c597802707321d0c442875b10fe413c440882b11061eac016801105f21bcc14d8c9700560eec1e080670a6245ac1a789230b22163c0628219035a101c1d58039224a1a14a534027805a0084383801106421bb41bf882b006600c451a80070e0e2cbc03b916b093617c4037802680670044492892106421c1c597892900ee45ac01b8922805b00843c5802d24ea0044597803b069100c6010870700220e2ca61854501a21a044ac402d965e1e2c0108011005a007e0688685003d00b6597878b002200848868a3b0d02007a015c0410641008601080238022008c1938b5b0dee0e640158ac5253a21fc1748be48057001c193806106b2027c05283172bd22992011c0110046208c90680310e1a003c04f8a3a80430044005802b0042008e1ae839900450086008800b0056008401a92390062006c929800e80570c9c14d8b5a804300440158257001e21fc8868020800b00140164031a18621fc46b402d800e000405e8565018500ae46b825710fd008e625835c802f44dc3a1929d257a0bac38783d08027001c2ba9595002602640b782de801f0e6c00b4007805a) (ReplayFast.packedGroup 1 0x700b2001c00e800900be134c0028061297e0054006854105be05d404389b70b121564036870500020d641dc839302fe04440018b2f0e86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32722 : (runProg 6 (evenMask 217) (s32722,get4 s32722 0) p32722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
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
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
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
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h91 h94 h96 h103 h106 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32722 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7801,(R u1 Z4 1)⟩,⟨(R u91 Z961 91),Z4714,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1833 4),Z5845,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R Z6943 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,Z5188,Z1135,Z1135⟩,⟨(R u103 Z2012 103),Z6170,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7182,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4294,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1293,Z5361,Z1293,Z1293⟩,⟨Z2198,(R Z6454 u94 94),Z2198,Z2198⟩,⟨(R u121 Z2979 121),(R Z7430 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4615,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1498 u94 94),(R Z5674 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2428,Z6734,Z2428,Z2428⟩,⟨Z3422,Z7586,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z5079,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7005 u46 46),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z4143,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,(R Z5232 u124 124),Z1172,Z1172⟩,⟨Z2047,Z6258,Z2047,Z2047⟩,⟨(R u128 Z2894 128),(R Z7224 u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z517 u27 27),Z4389,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1334,(R Z5403 u114 114),Z1334,Z1334⟩,⟨Z2240,(R Z6524 u47 47),Z2240,Z2240⟩,⟨(R Z3075 u64 64),(R Z7464 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4640 u124 124),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5694 u114 114),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u128 Z2486 128),(R Z6802 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3505,(R Z7650 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z5113,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,Z6030,Z1925,Z1925⟩,⟨(R u117 Z2741 117),(R Z7078 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z4183,Z281,Z281⟩,⟨(R Z1208 u32 32),Z5287,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2067,Z6322,Z2067,Z2067⟩,⟨(R u57 Z2922 57),(R Z7284 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4416,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),(R Z5529 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6590 u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7509 u47 47),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4664 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5799 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6875 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3583,(R Z7691 u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3860,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,Z5167,Z1103,Z1103⟩,⟨Z1965,Z6102,Z1965,Z1965⟩,⟨(R u53 Z2758 53),Z7122,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4242 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1245 57),Z5308,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),Z6378,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R Z7388 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4504 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5567,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2336,(R Z6660 u46 46),Z2336,Z2336⟩,⟨Z3352,Z7541,Z3352,Z3352⟩⟩,⟨⟨(R Z913 u114 114),(R Z4688 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1788 u39 39),(R Z5823 u114 114),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2649,Z6917,Z2649,Z2649⟩,⟨Z3642,(R (R Z7744 u46 46) u94 94),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R (R Z7812 u46 46) u47 47),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z4722 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z5853 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,Z6964,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z173 68),Z3926,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,Z5200,Z1153,Z1153⟩,⟨(R u103 Z2020 103),Z6202,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7191,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4301 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1300,(R Z5387 u124 124),Z1300,Z1300⟩,⟨Z2216,(R Z6478 u46 46),Z2216,Z2216⟩,⟨(R u57 Z3001 57),Z7438,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4626 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1509,Z5678,Z1509,Z1509⟩,⟨(R (R Z2450 u79 79) u127 127),Z6758,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3465,Z7613,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z5083,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z5978,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),Z7017,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,(R Z4167 u114 114),Z228,Z228⟩,⟨Z1178,Z5251,Z1178,Z1178⟩,⟨(R Z2053 u39 39),(R Z6278 u46 46),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 Z2900 128),(R Z7244 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4401,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,Z5408,Z1338,Z1338⟩,⟨(R u42 Z2245 42),(R Z6549 u94 94),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7477,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5699 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2491,(R Z6826 u47 47),Z2491,Z2491⟩,⟨Z3534,Z7660,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5132 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z7086,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4198,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1216 96),(R Z5292 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2072,(R Z6334 u46 46),Z2072,Z2072⟩,⟨(R (R u57 Z2929 57) u61 61),Z7296,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4490 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1393 91),(R Z5553 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2293 u124 124),Z6606,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7516,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z859,(R Z4673 u114 114),Z859,Z859⟩,⟨(R u42 Z1726 42),(R (R Z5804 u114 114) u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6901,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,(R Z7708 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,(R Z5172 u114 114),Z1115,Z1115⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨(R u53 Z2762 53),(R Z7131 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4258,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),Z5332,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),Z6394,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),Z7399,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z645,(R Z4598 u114 114),Z645,Z645⟩,⟨Z1450,(R Z5572 u114 114),Z1450,Z1450⟩,⟨Z2346,(R Z6674 u46 46),Z2346,Z2346⟩,⟨Z3359,Z7552,Z3359,Z3359⟩⟩,⟨⟨Z917,(R Z4697 u124 124),Z917,Z917⟩,⟨Z1799,Z5828,Z1799,Z1799⟩,⟨Z2661,Z6926,Z2661,Z2661⟩,⟨Z3671,(R Z7761 u94 94),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R Z7833 u46 46),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5061,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z5858 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2691,Z6977,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z181 1),Z4122,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1158,(R Z5205 u124 124),Z1158,Z1158⟩,⟨(R u103 Z2025 103),(R Z6218 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7196,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z440,Z4305,Z440,Z440⟩,⟨Z1312,Z5392,Z1312,Z1312⟩,⟨Z2222,(R Z6494 u94 94),Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R Z7444 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4630,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5683,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6790 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3472,Z7634,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5103,Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z5994,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),(R Z7028 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z4171,Z251,Z251⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨(R u103 Z2057 103),Z6294,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2904,(R Z7261 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),Z4405,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1372 91),Z5413,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u42 Z2254 42),(R (R Z6560 u47 47) u94 94),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7483 u46 46) u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4652 u114 114),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1649 96),(R Z5705 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2495,Z6851,Z2495,Z2495⟩,⟨Z3547,Z7671,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z5136,Z1087,Z1087⟩,⟨(R Z1949 u46 46),Z6070,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2750 117),(R Z7092 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4222,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1223 96),(R Z5298 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R Z7303 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,Z4494,Z595,Z595⟩,⟨(R (R Z1415 u27 27) u32 32),Z5557,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6622,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3317,(R Z7523 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z877,(R Z4679 u114 114),Z877,Z877⟩,⟨(R Z1760 u106 106),Z5809,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z6906,Z2582,Z2582⟩,⟨Z3599,(R Z7724 u47 47),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1124 u94 94),(R Z5178 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,Z6134,Z1974,Z1974⟩,⟨(R u117 Z2783 117),Z7146,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4268,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5337 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6418,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7417,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4607,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1470 u61 61),Z5577,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u78 Z2378 78),Z6682,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3378,(R Z7558 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R Z941 u27 27),Z4702,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z1808 103),Z5833,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,Z6934,Z2666,Z2666⟩,⟨Z3690,(R Z7783 u46 46),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R (R Z7843 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z5069,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5866 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6988 u46 46),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z4127,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,Z5228,Z1165,Z1165⟩,⟨(R u103 Z2029 103),Z6234,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2881 u64 64),Z7200,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4374,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1322,(R Z5397 u114 114),Z1322,Z1322⟩,⟨Z2236,Z6510,Z2236,Z2236⟩,⟨Z3061,Z7456,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z716 15),Z4636,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5689,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2482,Z6798,Z2482,Z2482⟩,⟨Z3493,(R Z7644 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3795,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5109 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6014 u46 46),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),(R Z7034 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4176,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1198,(R Z5282 u124 124),Z1198,Z1198⟩,⟨(R u103 Z2061 103),Z6306,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2917 57),(R Z7275 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4412 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1378 91),Z5525,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2259,Z6578,Z2259,Z2259⟩,⟨(R u128 Z3196 128),Z7501,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z811,Z4658,Z811,Z811⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5793 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u128 Z2499 128),Z6861,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3566,(R Z7678 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3841,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1098,(R Z5162 u124 124),Z1098,Z1098⟩,⟨Z1959,(R Z6086 u46 46),Z1959,Z1959⟩,⟨(R u53 Z2754 53),(R Z7108 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4231 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,Z5303,Z1231,Z1231⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6362 u94 94),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2937 121),(R Z7353 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4498,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5562,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2322,(R Z6642 u47 47),Z2322,Z2322⟩,⟨Z3331,(R (R Z7528 u47 47) u94 94),Z3331,Z3331⟩⟩,⟨⟨Z892,(R (R Z4684 u114 114) u124 124),Z892,Z892⟩,⟨Z1765,(R Z5817 u114 114),Z1765,Z1765⟩,⟨Z2623,Z6911,Z2623,Z2623⟩,⟨Z3613,(R Z7733 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1128 u94 94),Z5183,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2007 103),(R Z6154 u46 46),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2806,Z7173,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),Z4287,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5356,Z1288,Z1288⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6434 u46 46),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z2953 57),Z7425,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4611 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1487,Z5582,Z1487,Z1487⟩,⟨(R u78 Z2389 78),(R Z6702 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3413,Z7573,Z3413,Z3413⟩⟩,⟨⟨(R u91 Z952 91),(R Z4710 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1825 4),(R (R Z5840 u114 114) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,Z6939,Z2672,Z2672⟩,⟨Z3707,(R (R Z7791 u46 46) u47 47),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z7806,(R u1 Z5 1)⟩,⟨Z966,Z4715,Z966,Z966⟩,⟨(R u4 Z1834 4),(R Z5847 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z6944,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R Z5190 u124 124),Z1137,Z1137⟩,⟨(R u103 Z2013 103),Z6174,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2819 53),(R Z7184 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4295,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1294,Z5383,Z1294,Z1294⟩,⟨(R Z2210 u47 47),Z6462,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z7431 u47 47),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4616,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1499,Z5675,Z1499,Z1499⟩,⟨(R u103 Z2429 103),Z6736,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3424,(R (R Z7593 u46 46) u94 94),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z5080,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1877 53),Z5966,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2721 53),(R Z7006 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4153,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1175,Z5233,Z1175,Z1175⟩,⟨Z2050,Z6262,Z2050,Z2050⟩,⟨Z2897,Z7229,Z2897,Z2897⟩⟩,⟨⟨(R u91 Z535 91),Z4390,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1335 u94 94),(R Z5404 u114 114),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,⟨Z3076,Z7468,Z3076,Z3076⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4641,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u91 Z1590 91),(R (R Z5695 u114 114) u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2487,(R Z6803 u47 47),Z2487,Z2487⟩,⟨Z3527,Z7655,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z5129,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z6034,Z1928,Z1928⟩,⟨(R u117 Z2742 117),(R Z7079 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4184,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1210 96),Z5288,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2068,Z6326,Z2068,Z2068⟩,⟨(R u57 Z2926 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4480,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1390 91),Z5530,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2290 u106 106),(R Z6592 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7510,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4665,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6878 u46 46) u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3585,(R (R Z7693 u46 46) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,Z5168,Z1105,Z1105⟩,⟨Z1966,Z6110,Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z7123,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4244 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R Z5310 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z6382,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z7389 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4506,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1431 96),Z5568,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2342,(R Z6662 u47 47),Z2342,Z2342⟩,⟨Z3353,(R Z7542 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z914 u114 114),Z4693,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1789,(R Z5824 u114 114),Z1789,Z1789⟩,⟨Z2658,Z6921,Z2658,Z2658⟩,⟨Z3647,(R (R Z7755 u46 46) u94 94),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3727,(R Z7813 u46 46),(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R Z4723 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R (R Z5854 u114 114) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2683,Z6966,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z174 68),Z3938,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,Z5201,Z1154,Z1154⟩,⟨(R u103 Z2021 103),Z6206,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2836 117),(R Z7192 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4302 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z5388,Z1302,Z1302⟩,⟨Z2219,(R Z6482 u47 47),Z2219,Z2219⟩,⟨(R u57 Z3002 57),Z7439,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4627 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1518,Z5680,Z1518,Z1518⟩,⟨Z2454,(R Z6761 u47 47),Z2454,Z2454⟩,⟨Z3469,(R Z7619 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z5084,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),Z5982,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),Z7020,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z238,(R Z4168 u114 114),Z238,Z238⟩,⟨Z1179,(R Z5252 u114 114),Z1179,Z1179⟩,⟨(R Z2054 u39 39),(R Z6282 u47 47),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2901,(R Z7245 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),Z4402,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1339 u94 94),(R Z5409 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2248,(R Z6550 u94 94),Z2248,Z2248⟩,⟨Z3158,(R Z7479 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z765 15),(R Z4649 u114 114),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1640 96),Z5700,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2492 128),Z6827,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3540,Z7661,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,Z5133,Z1070,Z1070⟩,⟨(R Z1945 u46 46),Z6050,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2747 117),Z7087,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4200,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1217 96),Z5294,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2073,(R Z6336 u46 46),Z2073,Z2073⟩,⟨(R u121 Z2930 121),Z7298,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4491 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,Z5554,Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),Z6610,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7518 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z864,(R Z4674 u114 114),Z864,Z864⟩,⟨(R u42 Z1729 42),(R Z5805 u114 114),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6902,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3593,Z7713,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1118,Z5174,Z1118,Z1118⟩,⟨Z1971,Z6126,Z1971,Z1971⟩,⟨(R u53 Z2763 53),(R (R Z7133 u46 46) u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4265,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5333,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2138 42),Z6402,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2946,Z7402,Z2946,Z2946⟩⟩,⟨⟨(R Z651 u79 79),(R Z4600 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1452,(R Z5573 u114 114),Z1452,Z1452⟩,⟨Z2347,(R Z6676 u46 46),Z2347,Z2347⟩,⟨Z3372,(R Z7553 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z924,(R Z4698 u124 124),Z924,Z924⟩,⟨(R u103 Z1802 103),(R Z5829 u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2662,(R Z6928 u46 46),Z2662,Z2662⟩,⟨Z3674,(R (R (R Z7763 u46 46) u47 47) u94 94),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R (R Z7837 u46 46) u47 47),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),Z5065,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R (R Z5860 u114 114) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2692,(R Z6979 u47 47),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z193 1),Z4124,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1160,Z5206,Z1160,Z1160⟩,⟨(R u103 Z2026 103),(R Z6222 u47 47),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2859,Z7197,Z2859,Z2859⟩⟩,⟨⟨(R Z461 u14 14),Z4306,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1313,Z5393,Z1313,Z1313⟩,⟨Z2224,Z6498,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R (R Z7449 u46 46) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4631,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,(R Z5684 u124 124),Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6791,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3488,Z7638,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5106,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z7029,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4172,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1186,Z5277,Z1186,Z1186⟩,⟨(R u103 Z2058 103),Z6298,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2905 128),(R Z7262 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4406,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1373 91),(R Z5415 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u42 Z2255 42),(R Z6562 u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7484 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4654,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5789,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2496 128),(R Z6853 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3548,(R Z7674 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5158,Z1088,Z1088⟩,⟨(R Z1950 u46 46),Z6074,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2751 117),Z7093,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4223,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1224,(R Z5299 u114 114),Z1224,Z1224⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6350,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2934 121),(R Z7304 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,Z4495,Z599,Z599⟩,⟨(R (R Z1416 u27 27) u32 32),Z5559,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6630,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3319,(R Z7525 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z882,(R Z4680 u114 114),Z882,Z882⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5811 u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2584,(R Z6907 u94 94),Z2584,Z2584⟩,⟨Z3601,Z7725,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R Z5179 u114 114),Z1125,Z1125⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u117 Z2787 117),(R Z7164 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,Z4277,Z384,Z384⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5338,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6422,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u57 Z2950 57),Z7421,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4608,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1471 u61 61),(R Z5578 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2382,(R (R Z6690 u46 46) u47 47),Z2382,Z2382⟩,⟨Z3380,(R (R Z7561 u46 46) u47 47),Z3380,Z3380⟩⟩,⟨⟨(R Z942 u27 27),Z4703,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1815,(R Z5835 u124 124),Z1815,Z1815⟩,⟨Z2667,Z6935,Z2667,Z2667⟩,⟨Z3691,(R Z7784 u47 47),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7844 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z5070 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z5869 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2715 u114 114),(R Z6989 u47 47),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z208 65),Z4134,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1166,(R Z5229 u114 114),Z1166,Z1166⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z7206,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4375,Z493,Z493⟩,⟨Z1328,Z5399,Z1328,Z1328⟩,⟨Z2237,Z6514,Z2237,Z2237⟩,⟨Z3072,(R Z7457 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z717 15),(R Z4637 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5690 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u128 Z2483 128),Z6799,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3495,(R Z7647 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z5110,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z6018 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),(R Z7050 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4178 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),Z5283,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2062 103),(R Z6310 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2918 57),(R Z7279 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4413,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1384 91),(R Z5526 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2261,Z6581,Z2261,Z2261⟩,⟨(R u128 Z3198 128),(R Z7502 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4659,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2500 128),Z6864,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3570,(R Z7679 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1099,Z5163,Z1099,Z1099⟩,⟨Z1961,(R Z6090 u47 47),Z1961,Z1961⟩,⟨(R u53 Z2755 53),Z7110,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4238,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R Z5304 u124 124),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6366,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7357 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4499,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u91 Z1422 91),(R Z5563 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2323,Z6646,Z2323,Z2323⟩,⟨Z3337,Z7534,Z3337,Z3337⟩⟩,⟨⟨Z895,(R Z4685 u114 114),Z895,Z895⟩,⟨Z1773,Z5819,Z1773,Z1773⟩,⟨Z2634,(R Z6913 u46 46),Z2634,Z2634⟩,⟨Z3620,(R (R Z7737 u46 46) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R Z5184 u124 124),Z1129,Z1129⟩,⟨(R u103 Z2008 103),(R Z6158 u47 47),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2807 53),Z7177,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4290 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1289,Z5358,Z1289,Z1289⟩,⟨(R (R u42 Z2162 42) u46 46),Z6442,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7426,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4612 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1495 u94 94),(R Z5584 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2390 78),Z6716,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3415,Z7576,Z3415,Z3415⟩⟩,⟨⟨(R u91 Z954 91),(R Z4711 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),(R Z5841 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,Z6940,Z2673,Z2673⟩,⟨Z3708,(R Z7792 u46 46),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7808 u46 46),(R u1 Z7 1)⟩,⟨Z970,Z4716,Z970,Z970⟩,⟨(R u4 Z1836 4),Z5848,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,Z6950,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,Z5194,Z1146,Z1146⟩,⟨(R u103 Z2014 103),Z6178,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z7185 u47 47),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z5385,Z1296,Z1296⟩,⟨(R Z2212 u47 47),Z6470,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,Z7432,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4624,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,Z5676,Z1505,Z1505⟩,⟨(R u103 Z2432 103),(R Z6745 u47 47),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3427,(R Z7602 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z5081,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z5970,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),Z7009,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4158,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1176,Z5249,Z1176,Z1176⟩,⟨(R Z2051 u39 39),Z6270,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2898,(R Z7234 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R Z541 u79 79),Z4391,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1336 u94 94),(R (R Z5405 u114 114) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,(R Z6538 u94 94),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7475 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4642,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1637 96),(R Z5696 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2488 128),Z6824,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3530,(R Z7656 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u117 Z1065 117),Z5130,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u117 Z2743 117),Z7083,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4190,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1212,(R Z5289 u124 124),Z1212,Z1212⟩,⟨Z2070,Z6329,Z2070,Z2070⟩,⟨(R u57 Z2927 57),(R Z7288 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4484,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1391 91),Z5551,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6594,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7512 u94 94),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4667,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5802 u114 114),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6879 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3586,(R Z7701 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3862,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,(R Z5169 u124 124),Z1108,Z1108⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R u53 Z2760 53),(R Z7124 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4246,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),Z5328,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),(R Z6386 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4508,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1432 96),(R Z5569 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2344,(R Z6664 u47 47),Z2344,Z2344⟩,⟨Z3355,(R Z7543 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R Z915 u114 114),Z4694,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z1796 103),(R (R Z5825 u114 114) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2659,Z6923,Z2659,Z2659⟩,⟨Z3649,(R (R Z7759 u46 46) u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R Z7819 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R Z4724 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z5855 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2684,Z6973,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z176 1),Z3954,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,(R Z5202 u114 114),Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z6210,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7193,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4303 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,Z5390,Z1305,Z1305⟩,⟨Z2220,(R Z6484 u47 47),Z2220,Z2220⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z7441 u47 47),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4628 u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5681 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,Z6774,Z2472,Z2472⟩,⟨Z3470,Z7625,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z5085 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5986,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2728 53),(R Z7023 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4169,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1180,Z5254,Z1180,Z1180⟩,⟨(R Z2055 u39 39),(R Z6284 u47 47),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z2902 128),(R Z7248 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4403,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1340 u94 94),Z5410,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2249,(R (R Z6554 u46 46) u94 94),Z2249,Z2249⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7480 u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4650 u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5702 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2493,(R Z6843 u94 94),Z2493,Z2493⟩,⟨Z3545,(R Z7663 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z5134,Z1076,Z1076⟩,⟨(R Z1946 u46 46),Z6054,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2748 117),Z7089,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨(R u96 Z1219 96),(R Z5295 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2076,(R Z6338 u47 47),Z2076,Z2076⟩,⟨(R u121 Z2931 121),Z7300,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4492 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,Z5555,Z1409,Z1409⟩,⟨Z2295,(R Z6614 u46 46),Z2295,Z2295⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7520,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z871,(R Z4675 u114 114),Z871,Z871⟩,⟨Z1735,Z5807,Z1735,Z1735⟩,⟨Z2576,Z6904,Z2576,Z2576⟩,⟨Z3595,Z7721,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R Z5175 u124 124),Z1121,Z1121⟩,⟨Z1972,(R Z6130 u94 94),Z1972,Z1972⟩,⟨(R u117 Z2781 117),(R Z7135 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4266,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5334 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2145 42),Z6406,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2947 57),Z7411,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4602,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1453,(R (R Z5574 u114 114) u124 124),Z1453,Z1453⟩,⟨Z2376,(R Z6678 u47 47),Z2376,Z2376⟩,⟨Z3373,(R Z7554 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z930,(R Z4700 u124 124),Z930,Z930⟩,⟨(R u103 Z1803 103),Z5830,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2663,(R Z6929 u47 47),Z2663,Z2663⟩,⟨Z3675,(R Z7773 u47 47),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7838 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5066,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5863 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,Z6985,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z202 65),Z4125,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,Z5226,Z1161,Z1161⟩,⟨(R u103 Z2027 103),(R Z6224 u47 47),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2878,(R Z7198 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z472 78),Z4307,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,(R Z5394 u124 124),Z1316,Z1316⟩,⟨Z2228,Z6502,Z2228,Z2228⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7450 u47 47) u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4632,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),Z5685,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6796 u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3489,(R Z7639 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z5107,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6006,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2735 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4174,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1189,Z5278,Z1189,Z1189⟩,⟨(R u103 Z2059 103),Z6302,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2908,(R Z7269 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),Z4407,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1375 91),Z5523,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u42 Z2256 42),Z6570,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7486 u47 47),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4655,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5790 u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2497 128),Z6856,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3550,(R Z7675 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5159 u114 114),Z1090,Z1090⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R Z7103 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4228,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),(R (R Z5300 u114 114) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6354,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2935 121),Z7338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4496,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5560 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6634,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,(R Z7526 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z885,(R (R Z4682 u114 114) u124 124),Z885,Z885⟩,⟨(R (R Z1763 u106 106) u114 114),Z5812,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2585,Z6908,Z2585,Z2585⟩,⟨Z3602,(R (R Z7727 u46 46) u47 47),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1126 u94 94),(R (R Z5180 u114 114) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u117 Z2788 117),(R (R Z7167 u46 46) u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,Z4282,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5354,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6426,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z2951 57),Z7423,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4609 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1472 u61 61),Z5579,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u78 Z2383 78),(R (R Z6692 u46 46) u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3385,(R Z7562 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z945 91),Z4704,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1818,(R Z5838 u114 114),Z1818,Z1818⟩,⟨Z2668,(R Z6936 u94 94),Z2668,Z2668⟩,⟨Z3692,(R Z7787 u46 46),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7846 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z5071,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5954,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6992 u94 94),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z4135,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨Z2044,Z6242,Z2044,Z2044⟩,⟨Z2892,(R Z7212 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z500 15),Z4376,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1329,(R Z5400 u124 124),Z1329,Z1329⟩,⟨Z2238,(R Z6518 u46 46),Z2238,Z2238⟩,⟨(R Z3073 u64 64),(R Z7458 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4638 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5691,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2484,Z6800,Z2484,Z2484⟩,⟨Z3498,(R (R Z7648 u46 46) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z5111,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R Z6020 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),Z7071,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4181,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1205,Z5285,Z1205,Z1205⟩,⟨(R u103 Z2065 103),Z6314,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2920 57),(R Z7280 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4414,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1385 91),Z5527,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2267,Z6582,Z2267,Z2267⟩,⟨(R Z3209 u94 94),Z7503,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u1 Z819 1),Z4660,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),(R Z5796 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2502,(R Z6870 u46 46),Z2502,Z2502⟩,⟨Z3581,(R (R Z7682 u46 46) u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3858,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1100,Z5165,Z1100,Z1100⟩,⟨Z1962,(R Z6092 u47 47),Z1962,Z1962⟩,⟨(R u53 Z2756 53),(R Z7114 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4239,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z5305,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6370,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),(R Z7367 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4500,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1423 91),Z5564,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z6654,Z2325,Z2325⟩,⟨Z3341,(R Z7536 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z901,(R Z4686 u114 114),Z901,Z901⟩,⟨Z1779,(R Z5820 u124 124),Z1779,Z1779⟩,⟨Z2635,(R Z6914 u47 47),Z2635,Z2635⟩,⟨Z3633,(R (R Z7738 u47 47) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1131,Z5185,Z1131,Z1131⟩,⟨(R u103 Z2010 103),(R Z6160 u47 47),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7179,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4291 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1290,Z5359,Z1290,Z1290⟩,⟨Z2189,Z6450,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7428,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4613,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1496 u94 94),Z5672,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2394 78),Z6719,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3417,Z7583,Z3417,Z3417⟩⟩,⟨⟨Z956,(R Z4712 u124 124),Z956,Z956⟩,⟨(R u4 Z1828 4),Z5843,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2674,Z6941,Z2674,Z2674⟩,⟨Z3710,(R Z7794 u47 47),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R Z7809 u47 47),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z4721 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R Z5850 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,Z6952,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,Z5196,Z1151,Z1151⟩,⟨(R u103 Z2016 103),(R Z6194 u94 94),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2833 117),Z7190,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4299,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,Z5386,Z1299,Z1299⟩,⟨(R Z2215 u47 47),Z6474,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7437,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4625 u114 114),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1507,(R Z5677 u124 124),Z1507,Z1507⟩,⟨(R u103 Z2438 103),Z6750,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3430,Z7607,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z5082 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1881 53),Z5974,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2724 53),Z7014,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,(R Z4166 u114 114),Z225,Z225⟩,⟨Z1177,Z5250,Z1177,Z1177⟩,⟨(R Z2052 u39 39),Z6274,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z2899 128),(R Z7235 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z546,(R Z4398 u114 114),Z546,Z546⟩,⟨(R Z1337 u94 94),(R Z5406 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2243 42),(R Z6546 u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7476 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4643,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 Z1638 96),Z5698,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2490 128),(R Z6825 u46 46),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3531,(R Z7657 u47 47),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z5131,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1936,Z6042,Z1936,Z1936⟩,⟨(R u117 Z2744 117),(R Z7085 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z304 u39 39),Z4192,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1213 96),Z5290,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,Z6330,Z2071,Z2071⟩,⟨(R u57 Z2928 57),(R Z7290 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4488,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1392 91),Z5552,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6602,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7513,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u65 Z854 65),Z4668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1720 42),(R Z5803 u114 114),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3863,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,Z5170,Z1114,Z1114⟩,⟨Z1969,Z6118,Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R Z7128 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4248,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5331,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2128 121),(R Z6390 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),(R Z7395 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4592,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨Z2345,Z6666,Z2345,Z2345⟩,⟨Z3357,Z7544,Z3357,Z3357⟩⟩,⟨⟨(R Z916 u114 114),Z4696,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u103 Z1797 103),(R Z5826 u114 114),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2660,Z6925,Z2660,Z2660⟩,⟨Z3651,(R (R Z7760 u47 47) u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7821,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z5059,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R (R Z5857 u114 114) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,Z6976,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z180 1),Z3966,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,Z5204,Z1156,Z1156⟩,⟨(R u103 Z2024 103),Z6214,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2845 117),Z7195,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R Z4304 u124 124),Z436,Z436⟩,⟨Z1310,(R Z5391 u114 114),Z1310,Z1310⟩,⟨Z2221,Z6486,Z2221,Z2221⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7442,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u15 Z707 15),Z4629,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5682,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6781,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3471,(R Z7633 u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z5086,Z1018,Z1018⟩,⟨(R u117 Z1903 117),(R Z5990 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),(R Z7027 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4170,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,(R Z5255 u124 124),Z1181,Z1181⟩,⟨Z2056,Z6286,Z2056,Z2056⟩,⟨(R u128 Z2903 128),(R (R Z7254 u47 47) u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4404,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1370 91),(R Z5412 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u42 Z2253 42),(R (R Z6558 u47 47) u94 94),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7481,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4651 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5703,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2494 128),(R (R Z6845 u47 47) u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3546,Z7665,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R Z5135 u124 124),Z1079,Z1079⟩,⟨(R Z1948 u46 46),(R Z6062 u94 94),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),(R Z7091 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4220,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),Z5296,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2082,(R Z6340 u47 47),Z2082,Z2082⟩,⟨(R u121 Z2932 121),Z7301,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4493,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,(R Z5556 u124 124),Z1410,Z1410⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6618 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7522 u94 94),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z875,(R Z4678 u114 114),Z875,Z875⟩,⟨Z1739,(R Z5808 u124 124),Z1739,Z1739⟩,⟨Z2581,Z6905,Z2581,Z2581⟩,⟨Z3596,(R Z7723 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1123 u94 94),Z5176,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,Z6133,Z1973,Z1973⟩,⟨(R u117 Z2782 117),(R Z7142 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4267,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5336,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u42 Z2151 42),(R Z6410 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2948 57),(R Z7413 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4604,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1469 u61 61),(R Z5575 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2377,(R Z6680 u47 47),Z2377,Z2377⟩,⟨Z3375,(R Z7557 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z938 u27 27),Z4701,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1805,(R Z5832 u124 124),Z1805,Z1805⟩,⟨Z2665,Z6933,Z2665,Z2665⟩,⟨Z3677,(R Z7779 u47 47),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7840 u47 47),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z5067 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5864,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6987,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z4126,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,Z5227,Z1163,Z1163⟩,⟨(R u103 Z2028 103),Z6226,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2880 u64 64),(R Z7199 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4373,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,Z5395,Z1317,Z1317⟩,⟨Z2233,Z6506,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7455,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4634,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u63 Z1568 63),(R Z5687 u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2481,Z6797,Z2481,Z2481⟩,⟨Z3491,Z7641,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3794,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5108,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6010,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7032 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z263 78),Z4175,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1192,Z5281,Z1192,Z1192⟩,⟨(R u103 Z2060 103),Z6304,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2914 57),(R Z7274 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4410 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1377 91),Z5524,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2258 42),Z6574,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7496,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4656,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5792,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2498,(R Z6860 u47 47),Z2498,Z2498⟩,⟨Z3563,Z7676,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3840,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1093,Z5161,Z1093,Z1093⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨Z2753,Z7107,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R Z4230 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),(R Z5301 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6358,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2936 121),(R Z7340 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4497,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1420 u32 32),Z5561,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6638 u46 46),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3325,(R (R Z7527 u46 46) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z888,(R (R Z4683 u114 114) u124 124),Z888,Z888⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5814 u124 124),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2613,Z6910,Z2613,Z2613⟩,⟨Z3603,(R Z7728 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1127 u94 94),(R Z5181 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2005 103),Z6150,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2789 117),(R Z7168 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4283,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5355,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2160 42),Z6430,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7424 u94 94),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4610 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1473 u61 61),(R Z5581 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u78 Z2384 78),(R Z6694 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3412,Z7567,Z3412,Z3412⟩⟩,⟨⟨(R u91 Z948 91),(R Z4709 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),(R Z5839 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z6937,Z2671,Z2671⟩,⟨Z3696,(R Z7788 u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7849 u46 46) u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z5076,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,Z5958,Z1865,Z1865⟩,⟨(R Z2717 u124 124),(R (R Z6997 u46 46) u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z4142,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1169,Z5231,Z1169,Z1169⟩,⟨Z2045,(R Z6254 u94 94),Z2045,Z2045⟩,⟨(R u128 Z2893 128),Z7222,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z506 15),Z4385,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1330,Z5401,Z1330,Z1330⟩,⟨Z2239,(R Z6522 u47 47),Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z7462,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4639 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1581 96),(R Z5693 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2485,Z6801,Z2485,Z2485⟩,⟨Z3500,(R (R Z7649 u47 47) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5112 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z7077,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z277,Z4182,Z277,Z277⟩,⟨(R Z1207 u32 32),(R Z5286 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2066 103),Z6318,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2921 57),(R Z7283 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4415,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),Z5528,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2273,(R Z6586 u46 46),Z2273,Z2273⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7507,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4662 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5798,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6874 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3582,(R Z7688 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3859,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1101,(R Z5166 u114 114),Z1101,Z1101⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u53 Z2757 53),Z7119,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4240,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1244 57),(R Z5307 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z6374,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),(R Z7385 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4502 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5566 u114 114),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2334,(R Z6658 u46 46),Z2334,Z2334⟩,⟨Z3351,Z7537,Z3351,Z3351⟩⟩,⟨⟨Z911,(R Z4687 u114 114),Z911,Z911⟩,⟨(R Z1787 u39 39),Z5821,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,Z6915,Z2639,Z2639⟩,⟨Z3641,(R Z7739 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R Z5187 u124 124),Z1134,Z1134⟩,⟨(R u103 Z2011 103),Z6162,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2810 53),Z7181,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4293,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1291,(R Z5360 u124 124),Z1291,Z1291⟩,⟨Z2191,(R Z6453 u94 94),Z2191,Z2191⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7429,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4614,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1497 u94 94),Z5673,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2395 u106 106),Z6725,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3418,(R Z7584 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u91 Z958 91),Z4713,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),(R Z5844 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R Z6942 u46 46),Z2675,Z2675⟩,⟨Z3712,Z7797,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32722 ok32722)
