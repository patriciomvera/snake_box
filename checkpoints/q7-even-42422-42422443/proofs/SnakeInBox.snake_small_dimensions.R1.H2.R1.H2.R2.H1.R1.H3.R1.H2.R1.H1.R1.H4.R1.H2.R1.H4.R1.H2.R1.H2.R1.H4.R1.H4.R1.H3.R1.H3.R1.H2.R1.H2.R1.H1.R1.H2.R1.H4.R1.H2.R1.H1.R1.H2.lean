import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s37022 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 10805829777) (lf 963869286907691060) (lf 10805829777) (lf 10805829777)) (node (lf 4765294659) (lf 1080987063388209228) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 140752253468686) (lf 15638257893) (lf 15638257893))) (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 3959808043) (lf 981883680853491758) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 1022435872064864268) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657386792662171696) (lf 1153009475872096282) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013756563) (lf 131950321729582) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 837768491972378676) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272279) (lf 1022418281489170468) (lf 15101272279) (lf 15101272279)) (node (lf 16577798361) (lf 990895283120865316) (lf 16577798361) (lf 16577798361))) (node (node (lf 120407194820755) (lf 117653516156933) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 8412697182392592056374) (lf 1531963) (lf 1531963)) (node (lf 193520556769312) (lf 140754334302278) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244301) (lf 1153043562746331192) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 102265185206330) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 1026943867054456910) (lf 125357547602052) (lf 125357547602052)) (node (lf 909411) (lf 1153012774004375572) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 15906250917) (lf 1008908577555300398) (lf 15906250917) (lf 15906250917)) (node (lf 14430134419) (lf 140752723230734) (lf 14430134419) (lf 14430134419)) (node (lf 17248952497) (lf 6936723457217891975200) (lf 17248952497) (lf 17248952497))) (node (node (lf 118208171548823) (lf 1008905281637974068) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 963869282075787316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733439179) (lf 1022435873809694758) (lf 121510733439179) (lf 121510733439179)) (node (lf 1108019664322756792) (lf 990895283255083046) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14832607387) (lf 119855827861582) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150620029082) (lf 981886979388571706) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474209) (lf 6493974566855176880140) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277079) (lf 999920076172542012) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 139648580960332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 8486529212276024311894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859787) (lf 6789122477532624715798) (lf 1859787) (lf 1859787))) (node (node (lf 79174434898054) (lf 117658348478550) (lf 79174434898054) (lf 79174434898054)) (node (lf 34637770743823) (lf 131948912164910) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232775720983) (lf 140754333892628) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 1153022670414479392) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 1008906381015384118) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 9371954894725486215220) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1022421581366280248) (lf 53332690034767) (lf 53332690034767)) (node (lf 1720444884026638398) (lf 7010609521500759752752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990895282853150860) (lf 1144034160575987717) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8523341883) (lf 8486466146488078221370) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 140752253452300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 1153030369411907652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598033) (lf 3359083) (lf 598033) (lf 598033)) (node (lf 3825541157) (lf 1080983767940464730) (lf 3825541157) (lf 3825541157)) (node (lf 1908937) (lf 9371981942711529554020) (lf 1908937) (lf 1908937)) (node (lf 7584211047) (lf 8191201127926667378710) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187981) (lf 102258474074117) (lf 1187981) (lf 1187981)) (node (lf 3691405331) (lf 1144037459110920238) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 1022408385615937568) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 7969876233336327274528) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 963872583899070522) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651826838) (lf 1026920777310109750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612375) (lf 1022435875420307518) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 999920075367235632) (lf 3162371) (lf 3162371))) (node (node (lf 122608365592731) (lf 98966650126382) (lf 122608365592731) (lf 122608365592731)) (node (lf 139650796011678) (lf 9371981919621785370682) (lf 139650796011678) (lf 139650796011678)) (node (lf 131407277777063) (lf 1153012773601722382) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 140752254074968) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 15100813465) (lf 1080962877219536948) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 1144040757645852748) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 6789077440436839301140) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767374980) (lf 3391869) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1400995) (lf 837769590141796398) (lf 1400995) (lf 1400995)) (node (lf 16107962568) (lf 140754333827084) (lf 16107962568) (lf 16107962568)) (node (lf 132507192074417) (lf 990895282449776666) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3556974613) (lf 139646432821255) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740197) (lf 8412553066105004310580) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 1022425978070679588) (lf 15101272265) (lf 15101272265)) (node (lf 17248985305) (lf 1044956070835716132) (lf 17248985305) (lf 17248985305))) (node (node (lf 120409073868947) (lf 123154362794060) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 8412724203990356328502) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 140752723837016) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211535) (lf 8191210156016643063868) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 10773348927599102173188) (lf 1008908581716361274) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 56630687948871) (lf 1035953265466703950) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 7010609506107596963860) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 10604290094) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684927117) (lf 1144016568389681198) (lf 12684927117) (lf 12684927117)) (node (lf 5570600981) (lf 1022407285298987028) (lf 5570600981) (lf 5570600981)) (node (lf 974899) (lf 6936768493214165762080) (lf 974899) (lf 974899))) (node (node (lf 118209782145171) (lf 1035926879402246196) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 1080962874132250676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 1022418282294476848) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 8191210143922015158310) (lf 2056411) (lf 2056411))) (node (node (lf 12684894349) (lf 139646903238734) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 1080966172667117626) (lf 1548349) (lf 1548349)) (node (lf 17248821409) (lf 1153009474932572172) (lf 17248821409) (lf 17248821409)) (node (lf 3195163) (lf 990899682912272446) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 125354929586254) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 8412724223781565628506) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 990879889018322966) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 125354929856612) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 1026938369496236078) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151174) (lf 1022413882503069718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 7969840204539308245024) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 1035927978913873974) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669479) (lf 9372026952319524274228) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701903) (lf 1044959920468590648) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204310257855) (lf 990895283926171696) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606352326811) (lf 1080987064797626464) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576148527) (lf 8412697184591615311930) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644005) (lf 7305586271203111387150) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 1044956072983199812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 1080987066475348064) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1022398488668962828) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 990899680227917846) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 8926117934) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1080990361923141678) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1022420480244023328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023655) (lf 1153040262600785952) (lf 2023655) (lf 2023655))) (node (node (lf 1270046982567772170) (lf 1008908580172857402) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825655849) (lf 981884780365332534) (lf 3825655849) (lf 3825655849)) (node (lf 1144037465621479638) (lf 1022425980218163268) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3416479) (lf 1153049059767681072) (lf 3416479) (lf 3416479))) (node (node (lf 122608365592719) (lf 10603839534) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228358177) (lf 131948912164940) (lf 4228358177) (lf 4228358177)) (node (lf 9076870068535266394310) (lf 1153018271159943182) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 100066161967158) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1026938369496236110) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 6789122476433113088020) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 12550758539) (lf 1008906378532012078) (lf 12550758539) (lf 12550758539)) (node (lf 131956429357200) (lf 1022408384407977998) (lf 131956429357200) (lf 131956429357200)) (node (lf 141303419347177) (lf 7969885237237047148570) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147957909) (lf 837768495663366196) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 98961281613876) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 140752723410980) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16443449529) (lf 990888686185218086) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805797005) (lf 131948912148485) (lf 10805797005) (lf 10805797005)) (node (lf 11584834534455803985946) (lf 8486529194683838267446) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 17248821471) (lf 17181728988) (lf 17248821471) (lf 17248821471)) (node (lf 3178773) (lf 1153029269363392572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 12148088997) (lf 1144016570537721914) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821735768226848774) (lf 1144046255204073550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941731) (lf 1153025968144105492) (lf 1941731) (lf 1941731))) (node (node (lf 1155211) (lf 100066162434102) (lf 1155211) (lf 1155211)) (node (lf 1062946280492531852) (lf 123151745384494) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 186922480205844) (lf 1022420479438716948) (lf 186922480205844) (lf 186922480205844)) (node (lf 1666396739890462770) (lf 8191147090228696973344) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026202252887867526) (lf 837769590141796357) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930791) (lf 8855401024664405458996) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675162) (lf 1022425978875985968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3113020) (lf 140752253665318) (lf 3113020) (lf 3113020))) (node (node (lf 14832279693) (lf 981902375571374166) (lf 14832279693) (lf 14832279693)) (node (lf 499765) (lf 1008908577555464250) (lf 499765) (lf 499765)) (node (lf 811043) (lf 1153018271025725452) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 1153030369009254462) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 1035927981128999046) (lf 981902377114878038) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512069) (lf 9371972930014716657754) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 6936768487716607623190) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 131951999623280) (lf 3288473613) (lf 3288473613)) (node (lf 16174686377) (lf 1008926169741606958) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 1022435872735952918) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056518695862450) (lf 1153024869437767712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 1144014369366392839) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 8264979114614571089974) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364418639) (lf 1130507972691607612) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099733975230) (lf 990896383437815856) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014166282383) (lf 1035953267681312868) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911309471) (lf 8412724206189379584058) (lf 105015911309471) (lf 105015911309471)) (node (lf 8707908163813707907236) (lf 6936696425724523053070) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 990910678565584966) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384583) (lf 3457393) (lf 1384583) (lf 1384583)) (node (lf 15637749927) (lf 1144039660281905252) (lf 15637749927) (lf 15637749927)) (node (lf 119860392116362) (lf 1022407284762116108) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523735087) (lf 990910675344359446) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422773267) (lf 119852807602181) (lf 3422773267) (lf 3422773267)) (node (lf 12550824099) (lf 819754093462863924) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1022425977802244128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 1153043561135718432) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550660251) (lf 1035930177937129530) (lf 12550660251) (lf 12550660251)) (node (lf 101717107974313) (lf 1144014369366589494) (lf 101717107974313) (lf 101717107974313)) (node (lf 1144037465621446814) (lf 1044959921273897028) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178761) (lf 1153024871048380472) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 125354929586222) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094107697) (lf 1035945568885194828) (lf 4094107697) (lf 4094107697)) (node (lf 1908841) (lf 990895281644470286) (lf 1908841) (lf 1908841)) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1026920781202620470) (lf 11476983971) (lf 11476983971)) (node (lf 6778626117) (lf 1008926169741606990) (lf 6778626117) (lf 6778626117)) (node (lf 909421) (lf 990879888884105236) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 12684976293) (lf 102259682132014) (lf 12684976293) (lf 12684976293)) (node (lf 745555) (lf 1022425976594284558) (lf 745555) (lf 745555)) (node (lf 16175177905) (lf 1153043560733065242) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777027746147745798) (lf 963869282075574277) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 1026919677798481972) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765570287405265141786) (lf 1022420480646676518) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 15638143161) (lf 7010591501604692099110) (lf 15638143161) (lf 15638143161))) (node (node (lf 12684845205) (lf 139647037456460) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648923) (lf 9371981917422762115126) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345474265) (lf 5903597691702104670220) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293461) (lf 1153030368875036732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 123155906297932) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 8855419057754612645974) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958115) (lf 140752253517844) (lf 1958115) (lf 1958115))) (node (node (lf 9961593089371192508422) (lf 10604306508) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941189349391) (lf 117653516173358) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106587207) (lf 124809334915092) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 7010591498306157215776) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 100064484229174) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 8855419039062914973748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305051) (lf 140749300326448) (lf 15101305051) (lf 15101305051)) (node (lf 69826975096895) (lf 990893084902883376) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 990879889287708812) (lf 1008926172358901850) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1548469) (lf 1144016568389845050) (lf 1548469) (lf 1548469)) (node (lf 1859747) (lf 990896381021896716) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 140752253861950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204807) (lf 3539303) (lf 204807) (lf 204807)) (node (lf 3288670247) (lf 1144031963700510806) (lf 3288670247) (lf 3288670247)) (node (lf 1646789) (lf 9371972933313251541088) (lf 1646789) (lf 1646789)) (node (lf 16175177957) (lf 7010609507207108591638) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 98964972404782) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 1144034160575987758) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 140752723296278) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 990896382364074016) (lf 2023543) (lf 2023543))) (node (node (lf 14563877013) (lf 102263641702458) (lf 14563877013) (lf 14563877013)) (node (lf 7010591510958326464662) (lf 100060793241654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195679) (lf 1044959920737026108) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249067233) (lf 1153029268558086192) (lf 17249067233) (lf 17249067233))) (node (node (lf 105014032031895) (lf 1144040758115811430) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015844192414) (lf 8486529196882861523002) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273252903) (lf 1153011674090078222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 140752253927494) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 12416589993) (lf 837768490630152238) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 1022420478901846028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 140752253534230) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 123154362794030) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 8486322028001467220020) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 140752723378208) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 990888686051000356) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 1144016568389681157) (lf 12550627467) (lf 12550627467)) (node (lf 12416639129) (lf 8486466144289054965814) (lf 12416639129) (lf 12416639129)) (node (lf 193520556818520) (lf 124809335324742) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293449) (lf 1153030368606601272) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 819754098831573044) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969646010416) (lf 1026940568519524428) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 13282128667113555558440) (lf 1153025967741452302) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 15100813471) (lf 981883685417205812) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 1144037459110920268) (lf 13356277955) (lf 13356277955)) (node (lf 16175145191) (lf 1153043559927758862) (lf 16175145191) (lf 16175145191))) (node (node (lf 1384601) (lf 3187075) (lf 1384601) (lf 1384601)) (node (lf 3959775267) (lf 1008905279020367918) (lf 3959775267) (lf 3959775267)) (node (lf 12322920488879339945998) (lf 124809334849548) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792527921200) (lf 6936768489915630878746) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14161240211) (lf 131948911902727) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608782372) (lf 7896044232040197341236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123709622509721) (lf 1022420480512458788) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577798329) (lf 1153024869706203172) (lf 16577798329) (lf 16577798329))) (node (node (lf 102815008776331) (lf 117656804573260) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638710399003) (lf 8486484158687564480566) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025212121) (lf 124809335472216) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260685) (lf 7305766440476973973564) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 10773132748219717271556) (lf 102265185222714) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125357748953220) (lf 1035951066443415630) (lf 125357748953220) (lf 125357748953220)) (node (lf 909387) (lf 6936768486617095995412) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 98965106622469) (lf 13624270987) (lf 13624270987)) (node (lf 12685025421) (lf 1026922976333217838) (lf 12685025421) (lf 12685025421)) (node (lf 14698569923) (lf 140754333843470) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014896) (lf 7010510433512864399392) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118209782161559) (lf 1026919680013271092) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 981883680853704756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 1044959919260631078) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153056760108089528) (lf 1153024869840420902) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805747853) (lf 123154362794062) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150619963546) (lf 1008908577555447866) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821465) (lf 6936696424625011425292) (lf 17248821465) (lf 17248821465)) (node (lf 3293463) (lf 140752253845564) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3440993) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 117658348077134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 9371972927815693402198) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 6936696430122569564182) (lf 1859755) (lf 1859755))) (node (node (lf 86871083442310) (lf 119857371717722) (lf 86871083442310) (lf 86871083442310)) (node (lf 34637770711055) (lf 139646433083438) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 1022405086409916438) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 7010609512704666730528) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 1008906381149601846) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 8486529193584326639668) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 1022424879901212728) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884494345342271550) (lf 7231970450385677025328) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88521357615255) (lf 1144034161180262490) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228309039) (lf 8855401027962940342330) (lf 4228309039) (lf 4228309039)) (node (lf 13134568226422340206660) (lf 1153043559793541132) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3162407) (lf 990910678431367236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335897) (lf 3391851) (lf 335897) (lf 335897)) (node (lf 7046766629) (lf 1144034162723766362) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 9372026978707803340900) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 1153024868766679062) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 102263507337262) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 1035953265466703918) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 1022413883174158368) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 990899680899006496) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 981886979388424197) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1080963973643862070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 1044959920871243838) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227907) (lf 1044956071641022512) (lf 3227907) (lf 3227907))) (node (node (lf 105014031999119) (lf 100066161770542) (lf 105014031999119) (lf 105014031999119)) (node (lf 1144019321196298398) (lf 9372026955618059157562) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 135805324288167) (lf 6936768483318561112078) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473719) (lf 1153043564893814872) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 1144013272002838580) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 1144046255204073548) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 7969669061156398088212) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 1532075) (lf 100060658843694) (lf 1532075) (lf 1532075)) (node (lf 15034024080) (lf 1022399588314824718) (lf 15034024080) (lf 15034024080)) (node (lf 17248952559) (lf 1153024869035114522) (lf 17248952559) (lf 17248952559))) (node (node (lf 10182836929063844724740) (lf 139647037456430) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 8486340042399976734772) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272217) (lf 1022435873675477028) (lf 15101272217) (lf 15101272217)) (node (lf 17248985273) (lf 140752253648932) (lf 17248985273) (lf 17248985273))) (node (node (lf 120409073868939) (lf 125351037075461) (lf 120409073868939) (lf 120409073868939)) (node (lf 32439015923739) (lf 8486511180285328752694) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321433) (lf 140754334449752) (lf 15101321433) (lf 15101321433)) (node (lf 3244303) (lf 8560145037491505184828) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 1026922980225876026) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 1144039658134208590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 990895282047123476) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 10603577351) (lf 1155085) (lf 1155085)) (node (lf 15906349221) (lf 5235114030) (lf 15906349221) (lf 15906349221)) (node (lf 5973254165) (lf 1022408384810631188) (lf 5973254165) (lf 5973254165)) (node (lf 811091) (lf 7010555469509138186272) (lf 811091) (lf 811091))) (node (node (lf 118209782210711) (lf 1080962875541815348) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 1144013269854961716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 1022420481317765168) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056379) (lf 1153025969352065062) (lf 2056379) (lf 2056379))) (node (node (lf 14832377997) (lf 139647037456462) (lf 14832377997) (lf 14832377997)) (node (lf 4094124085) (lf 1144016568389828666) (lf 4094124085) (lf 4094124085)) (node (lf 9445746397716005191840) (lf 1153011673955860492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244315) (lf 8191237178713918963774) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 819747502366670982) (lf 126454441230414) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5973286981) (lf 8486511200076538052698) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1153009475603660822) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 125354929872996) (lf 2214731791) (lf 2214731791)) (node (lf 7583703081) (lf 1035945568885194798) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151126) (lf 1022420479572934678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 990895282852429856) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 1080963975053443126) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669463) (lf 837769591349788726) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909938767) (lf 140752723574840) (lf 52232909938767) (lf 52232909938767)) (node (lf 140203773386943) (lf 8191201142220318539824) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357582479) (lf 1080987064931844192) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705591) (lf 8486484160886587736122) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 1153003977508569102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 140752253911108) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 1144037461258649696) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 1022399588180606988) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 7969885235038023893014) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 9060335662) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1144040757645852718) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 1130506871300915232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023639) (lf 999920074293493792) (lf 2023639) (lf 2023639))) (node (node (lf 1270064574753816586) (lf 1026922978548154426) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825639465) (lf 1008906378532208694) (lf 3825639465) (lf 3825639465)) (node (lf 1008928926708973726) (lf 1022435875822960708) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3514795) (lf 7010609525898806263864) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 117658348077102) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228325425) (lf 139646433083468) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 990893082621181966) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3359055) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 963870386419318838) (lf 3422904355) (lf 3422904355)) (node (lf 5167947843) (lf 1035945568885194830) (lf 5167947843) (lf 5167947843)) (node (lf 16175145161) (lf 6936696429023057936404) (lf 16175145161) (lf 16175145161))) (node (node (lf 1812062219) (lf 3539325) (lf 1812062219) (lf 1812062219)) (node (lf 11879669925) (lf 1026920777309929518) (lf 11879669925) (lf 11879669925)) (node (lf 131956429357200) (lf 1022413881966198798) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175177961) (lf 1153040262198132762) (lf 16175177961) (lf 16175177961))) (node (node (lf 810731505810817156) (lf 837768495797583924) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 963869282075770932) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558297154224275482) (lf 140754334023716) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17248887001) (lf 8191147093527231856678) (lf 17248887001) (lf 17248887001))) (node (node (lf 12684894363) (lf 131950321729612) (lf 12684894363) (lf 12684894363)) (node (lf 11584825526706189451290) (lf 8855464076158700388406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101321377) (lf 17181925596) (lf 15101321377) (lf 15101321377)) (node (lf 3195157) (lf 7969885255928744820796) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 10603839564) (lf 15369314469) (lf 15369314469)) (node (lf 118210990497987) (lf 8265123247394833252438) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056429) (lf 990899680093700116) (lf 2056429) (lf 2056429))) (node (node (lf 1187981) (lf 102265185673274) (lf 1187981) (lf 1187981)) (node (lf 1062952877965000844) (lf 126450682921006) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 186922882859028) (lf 1022421578950361108) (lf 186922882859028) (lf 186922882859028)) (node (lf 2023669) (lf 8560081971703559094304) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551489900678) (lf 837769595174993974) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 9371909858729212428340) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 1022435874480783408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 25502253116) (lf 1153049059096592422) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832607381) (lf 1026938371845161046) (lf 14832607381) (lf 14832607381)) (node (lf 12685107381) (lf 1026922976333381690) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 1153022669072302092) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 990910678028714046) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 1008923974879150166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646791) (lf 9371981937213971415130) (lf 1646791) (lf 1646791)) (node (lf 893029) (lf 990888685111476246) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 131951999639664) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 1026940568519524398) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 124809334931478) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 7231979448788838760480) (lf 2007269) (lf 2007269))) (node (node (lf 14563877015) (lf 1144014369970962486) (lf 14563877015) (lf 14563877015)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357932668993614) (lf 1022424880169648188) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 9445881521099197104318) (lf 8191210149419573297200) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122606352326799) (lf 1144039658604183652) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866551) (lf 8486511182484352008250) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003056068993060733092) (lf 7010483402019495477262) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522863) (lf 1153040265150922822) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646727) (lf 3482023) (lf 1646727) (lf 1646727)) (node (lf 11879653541) (lf 1080990365010231398) (lf 11879653541) (lf 11879653541)) (node (lf 1495254455082893380) (lf 1022408384273760268) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7449731119) (lf 1153040261929697302) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 119855693643822) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8043600170231632674868) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1022435873407041568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 7010510435711887654948) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698143899) (lf 1080966172666970117) (lf 14698143899) (lf 14698143899)) (node (lf 101717107974297) (lf 8043744286519220420662) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144036915530088606) (lf 140752723673156) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211529) (lf 990896383974686776) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 126454441230382) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4094107681) (lf 1080981565829988428) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243941) (lf 1153024868229808142) (lf 62129454243941) (lf 62129454243941)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1035927980457377846) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1026940568519524430) (lf 125907571876035) (lf 125907571876035)) (node (lf 893027) (lf 1153009475469443092) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 102259816349742) (lf 12684976269) (lf 12684976269)) (node (lf 6107619411) (lf 124809334865934) (lf 6107619411) (lf 6107619411)) (node (lf 17248952553) (lf 6493992592248802672672) (lf 17248952553) (lf 17248952553))) (node (node (lf 84023517546404981246148614) (lf 963869285229969460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 1035926877187440692) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350227) (lf 1022421580158320678) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153056760913527000) (lf 8560118003799113007142) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14832328853) (lf 117653516173317) (lf 14832328853) (lf 14832328853)) (node (lf 105015911276699) (lf 9372026953419035902006) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890961569) (lf 6493893502061884063756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 990910677894496316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3244383) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 125354929586252) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 9371927891819419615318) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056431) (lf 1153043560330412052) (lf 2056431) (lf 2056431))) (node (node (lf 9961593105863866925062) (lf 10604290126) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637904994343) (lf 119852807864366) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106587159) (lf 1022439171136667668) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007219) (lf 7969822190140798730272) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 100064484245558) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 9371927873127721943092) (lf 105015777091763) (lf 105015777091763)) (node (lf 15034196186) (lf 140752723509296) (lf 15034196186) (lf 15034196186)) (node (lf 1720444884563640414) (lf 8191183127821809025072) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 990895282853200020) (lf 1026940570868416602) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1564735) (lf 8043744288718243676218) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 990899679556829196) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 1153043563148984382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335877) (lf 3211625) (lf 335877) (lf 335877)) (node (lf 3825541159) (lf 1008926173902405722) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 8855473106447699329120) (lf 14564270277) (lf 14564270277)) (node (lf 1974509) (lf 7305757412386998288406) (lf 1974509) (lf 1974509))) (node (node (lf 1187983) (lf 100064484048942) (lf 1187983) (lf 1187983)) (node (lf 3959857203) (lf 1026943867054456878) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 140754333909014) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 8191210140623480274976) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 102263507501114) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925158) (lf 963870381587398710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862871) (lf 140752723607612) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358904033) (lf 990900781484392496) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 122606218076311) (lf 1144040758250029158) (lf 122606218076311) (lf 122606218076311)) (node (lf 139650796044470) (lf 8855464078357723643962) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563847118798918) (lf 6936723447322287325198) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 1153043563685855302) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646725) (lf 3473779) (lf 1646725) (lf 1646725)) (node (lf 15637815465) (lf 98961147199534) (lf 15637815465) (lf 15637815465)) (node (lf 1495254455082844172) (lf 1022421578413490188) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1974385) (lf 1153043560464629782) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 125353251864622) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 8855256909476329340980) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288921) (lf 140754333990944) (lf 6510288921) (lf 6510288921)) (node (lf 17249001705) (lf 1153018272636338212) (lf 17249001705) (lf 17249001705))) (node (node (lf 14698111115) (lf 1144016568860000314) (lf 14698111115) (lf 14698111115)) (node (lf 12416622761) (lf 8855401025763917086774) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457315872) (lf 1022439174492110918) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326217) (lf 999920075904106552) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 837768497341087796) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969646010400) (lf 1080983764853276748) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 13282160193960348811304) (lf 1153029266276384782) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408193))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 1008905283181477940) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 1144039658134208588) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404873) (lf 1153049057485979662) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646745) (lf 3219847) (lf 1646745) (lf 1646745)) (node (lf 3959775243) (lf 1026919677798285358) (lf 3959775243) (lf 3959775243)) (node (lf 16175079625) (lf 1022439170599796748) (lf 16175079625) (lf 16175079625)) (node (lf 141303419363561) (lf 1153018271965249562) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 139646432821253) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608782356) (lf 8043618184630142189620) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14564384969) (lf 1022421580024102948) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 1153025969217847332) (lf 16577667257) (lf 16577667257))) (node (node (lf 120407194820747) (lf 119852807847941) (lf 120407194820747) (lf 120407194820747)) (node (lf 33539064487963) (lf 8855419040162426601526) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101321437) (lf 1022439175700070488) (lf 15101321437) (lf 15101321437)) (node (lf 3293453) (lf 7969849227131725791292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 963872585442574394) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 1080987063388209230) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 1153018271562596372) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 9060319237) (lf 11476885643) (lf 11476885643)) (node (lf 15906349233) (lf 1035930175722176558) (lf 15906349233) (lf 15906349233)) (node (lf 14698569875) (lf 1022399588717477908) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 1153012774809681952) (lf 974947) (lf 974947))) (node (node (lf 100615985488019) (lf 1026919677798285319) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 1008905279020580916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733373595) (lf 140752723427366) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153055660596461752) (lf 7231979452087373643814) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12684894357) (lf 131950321729614) (lf 12684894357) (lf 12684894357)) (node (lf 9224218816401005428890) (lf 1026922976333365306) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272225) (lf 7010483400919983849484) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 1153043563014766652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952419553286) (lf 119857371365454) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 9371981935014948159574) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 7010483406417541988374) (lf 2056363) (lf 2056363))) (node (node (lf 86871016292486) (lf 119857371734106) (lf 86871016292486) (lf 86871016292486)) (node (lf 91277957943850287122169894) (lf 981902372551442478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 47834326425623) (lf 1022407285433204758) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 7231970441589584003104) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1026920779524898870) (lf 5972893717) (lf 5972893717)) (node (lf 135802505339063) (lf 9371972909123995729972) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690001999) (lf 1022425979412856888) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304358953151) (lf 7305757426680649449520) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88521357615247) (lf 1026943869403299936) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 13134568226422340206628) (lf 1153002877996924942) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227943) (lf 1153040265016705092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598041) (lf 3441003) (lf 598041) (lf 598041)) (node (lf 3825606697) (lf 1026943870946803808) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 990896381692985366) (lf 7584211023) (lf 7584211023))) (node (node (lf 1319057) (lf 102263641554990) (lf 1319057) (lf 1319057)) (node (lf 12550840499) (lf 1080989262411497518) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 1130500274231050272) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 990900780410650656) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 981886982408585274) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 1144014369366573110) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 140752723623998) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260675) (lf 140752253747248) (lf 3260675) (lf 3260675))) (node (node (lf 122606218043535) (lf 102265185058862) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228358201) (lf 119852807864396) (lf 4228358201) (lf 4228358201)) (node (lf 128108608413863) (lf 990888684574605326) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 140752388325470) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 837769596852715574) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161633475) (lf 981902372551442510) (lf 14161633475) (lf 14161633475)) (node (lf 16175145189) (lf 1153003977911222292) (lf 16175145189) (lf 16175145189))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 1400971) (lf 100060793061422) (lf 1400971) (lf 1400971)) (node (lf 16107765904) (lf 1022405085873045518) (lf 16107765904) (lf 16107765904)) (node (lf 141303419363505) (lf 990896381961420826) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 819754097153851444) (lf 10268876947) (lf 10268876947)) (node (lf 103915996995749) (lf 8855274923874838855732) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 124809335046180) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443580633) (lf 6789194543922755797030) (lf 16443580633) (lf 16443580633))) (node (node (lf 8043618172539877081226) (lf 125353251864652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11584834534455804051498) (lf 8855446061760190873654) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 141302345490649) (lf 124809469722718) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260687) (lf 1153025970828460092) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 1035930179480633402) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 1080990361923141710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164704931299370) (lf 1153024868632461332) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1206973497100812292) (lf 10604306478) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498378748044) (lf 117653516156974) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 186922882973764) (lf 1022413882368851988) (lf 186922882973764) (lf 186922882973764)) (node (lf 811059) (lf 7969786161343779700768) (lf 811059) (lf 811059))) (node (node (lf 6715326495144419672198) (lf 1144013270325116980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1130506872374657072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3113068) (lf 1153030367398641702) (lf 3113068) (lf 3113068))) (node (node (lf 14832607393) (lf 981902372551442437) (lf 14832607393) (lf 14832607393)) (node (lf 499771) (lf 963872580610670650) (lf 499771) (lf 499771)) (node (lf 827491) (lf 6936768482219049484300) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 1153029269497610302) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 1035920284480454790) (lf 131951999451214) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 8855446081551400173658) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 7305658333195195957270) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 126454441484390) (lf 3288473615) (lf 3288473615)) (node (lf 7583703057) (lf 1080981565829988398) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038389123694614) (lf 1022424877619511318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 8191201133424225517600) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 1144014369366392837) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841255) (lf 837769591484006454) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 140754334187576) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106334) (lf 8560136023695180660784) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 105014166282391) (lf 1144037459715145824) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 8855419042361449857082) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 1153006176531857422) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309867) (lf 1153043563551637572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1187975) (lf 3408241) (lf 1187975) (lf 1187975)) (node (lf 11879653543) (lf 1035953269224816740) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 1022401787203895308) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 990900779739562006) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 117656670355502) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1144046255204073518) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 1130507970812559392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023607) (lf 1044956070567280672) (lf 2023607) (lf 2023607))) (node (node (lf 10671579283) (lf 1026922978682372154) (lf 10671579283) (lf 10671579283)) (node (lf 3825639449) (lf 1026920777310126134) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 124809335308356) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3547567) (lf 990895284463042616) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 119857371365422) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228325409) (lf 981902372551442508) (lf 4228325409) (lf 4228325409)) (node (lf 9076843046387410583718) (lf 1153022669206519822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 981884784928833590) (lf 11208532131) (lf 11208532131)) (node (lf 5167980613) (lf 1080981565829988430) (lf 5167980613) (lf 5167980613)) (node (lf 16175145129) (lf 7010483405318030360596) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 12685025451) (lf 1080963973643681838) (lf 12685025451) (lf 12685025451)) (node (lf 1728595) (lf 1022418280012775438) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 999920073890840602) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 98964972601396) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 981883680853688372) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154224209946) (lf 1022413883576811558) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17248886969) (lf 8560081975002093977638) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832378011) (lf 139646433067013) (lf 14832378011) (lf 14832378011)) (node (lf 105016045559987) (lf 9371972910223507357750) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345490593) (lf 140753059471464) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227925) (lf 990900782289698876) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 117658348077132) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 8412697199984778100822) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941707) (lf 1153029266679037972) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 102265185689658) (lf 1171471) (lf 1171471)) (node (lf 1062952877562298508) (lf 131948912148526) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1761367) (lf 1022424877485293588) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 1153018272367902752) (lf 2056437) (lf 2056437))) (node (node (lf 7896026205551422750854) (lf 837769595309211702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 8265123228703135580212) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 124809335144496) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 25502253116) (lf 6936804530807277813808) (lf 25502253116) (lf 25502253116))) (node (node (lf 14832607373) (lf 1035945570965700694) (lf 14832607373) (lf 14832607373)) (node (lf 12685107381) (lf 1035930175722340410) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 7010609501709550452748) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 1153040264614051902) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 1035945572643422294) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 9372026973210245202010) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 1153018271696814102) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 139648581017726) (lf 9731956877) (lf 9731956877)) (node (lf 131953274978448) (lf 1035947767908483118) (lf 131953274978448) (lf 131953274978448)) (node (lf 122610110881991) (lf 1022439171270885398) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 7305766425083811184672) (lf 2007221) (lf 2007221))) (node (node (lf 10805780629) (lf 102259682131973) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322647) (lf 8855274924974350483510) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195735) (lf 1022435875286089788) (lf 123710025195735) (lf 123710025195735)) (node (lf 9408965512754617893054) (lf 1153025970023153712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365609119) (lf 1144039658134208519) (lf 122608365609119) (lf 122608365609119)) (node (lf 140200551866527) (lf 8855446063959214129210) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 990879888481452046) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 999920076843630662) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 12416524453) (lf 1144040759793533030) (lf 12416524453) (lf 12416524453)) (node (lf 1495237412451287052) (lf 1022413881831981068) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194343) (lf 999920073622405142) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 119855827861550) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 8264961099116549947444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 124809335013408) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1153012775078117412) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1080966174076698682) (lf 12550627475) (lf 12550627475)) (node (lf 12416639157) (lf 8265105215404137693238) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 140754334285892) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1153025970560024632) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 131951999451182) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094042145) (lf 1144031961552699468) (lf 4094042145) (lf 4094042145)) (node (lf 62129454227529) (lf 990896381156114446) (lf 62129454227529) (lf 62129454227529)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1080963976731164726) (lf 12013887651) (lf 12013887651)) (node (lf 109964384813188) (lf 1080983764853276750) (lf 109964384813188) (lf 109964384813188)) (node (lf 893003) (lf 7231862348601457147924) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 12685025445) (lf 963872580610506798) (lf 12685025445) (lf 12685025445)) (node (lf 14698602707) (lf 1022439170734014478) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 1153011675298037792) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118207768879251) (lf 981883680853491717) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 1080962874132234292) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350219) (lf 1022424878693253158) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153056760913526968) (lf 1153022670817132582) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12684845197) (lf 117656804573262) (lf 12684845197) (lf 12684845197)) (node (lf 105015911211163) (lf 102259816497210) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248821469) (lf 1152999579327774732) (lf 17248821469) (lf 17248821469)) (node (lf 3211543) (lf 8191327249606954909756) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 126454441230412) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 8486511197877514797142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 1153049057888632852) (lf 1958091) (lf 1958091))) (node (node (lf 711647915559436422) (lf 10604306510) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189316623) (lf 123151745400878) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775721031) (lf 1044959918052671508) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 990893083829141536) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 981884780365135877) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957927) (lf 8486511179185817124916) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 140754334122032) (lf 1826911) (lf 1826911)) (node (lf 1720444884563640382) (lf 8560118009296671146032) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990895282853200012) (lf 1035947769988956250) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228341815) (lf 8265105217603160948794) (lf 4228341815) (lf 4228341815)) (node (lf 59930430971973) (lf 7969885229540465754124) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227941) (lf 1153049060707205182) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204817) (lf 3228009) (lf 204817) (lf 204817)) (node (lf 7046766631) (lf 1026940572411920474) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 9371981940512506298464) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 7969840199041750106134) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 100059182383111) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1035951066443415598) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1022424877887946778) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 8560145022098342395936) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 102263641718842) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925142) (lf 981884780365316150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162911) (lf 140754334220348) (lf 123710025162911) (lf 123710025162911)) (node (lf 17248952545) (lf 1153030368069730352) (lf 17248952545) (lf 17248952545))) (node (node (lf 105014032031887) (lf 1144046255673950320) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196298398) (lf 9371972912422530613306) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108203214782563847118798886) (lf 990883187016384526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 1153049061244076102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3539315) (lf 1253521) (lf 1253521)) (node (lf 15637881001) (lf 98961281417262) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 1022424876948422668) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657386792662171752) (lf 7010483408616565243930) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 126452763508782) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 9371765743541136310324) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438467608) (lf 1022408385884373028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249001689) (lf 990893084097576996) (lf 17249001689) (lf 17249001689))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 9371909859828724056118) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315872) (lf 1044959921408114758) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178765) (lf 1044956072177893432) (lf 3178765) (lf 3178765))) (node (node (lf 1297089471455625232) (lf 98966650322996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1441185969645944864) (lf 1144034160575987788) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 13282160193960214593576) (lf 1153030365788028942) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473729))))) (node (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (node (lf 123705863954577) (lf 1035926880945750068) (lf 123705863954577) (lf 123705863954577)) (node (lf 14161584323) (lf 1080990361923141708) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 5903633724897170210836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646761) (lf 3375485) (lf 1646761) (lf 1646761)) (node (lf 10994520702000933650442) (lf 1144013269854748718) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16175079569) (lf 1044959917515800588) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 7010609509406131847194) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 139646903238702) (lf 1220629) (lf 1220629)) (node (lf 11363464594523139899412) (lf 8264979113515059462196) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14564384921) (lf 1022424878559035428) (lf 14564384921) (lf 14564384921)) (node (lf 17248985321) (lf 1153029267752779812) (lf 17248985321) (lf 17248985321))) (node (node (lf 120409073901723) (lf 119855827861580) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 9371927874227233570870) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345490653) (lf 1044959922616074328) (lf 141302345490653) (lf 141302345490653)) (node (lf 3162383) (lf 990896384243122236) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 981886983952089146) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 1144037459110920270) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 1153022669609173012) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 119855827861509) (lf 13624369291) (lf 13624369291)) (node (lf 15906250893) (lf 1080966172666970158) (lf 15906250893) (lf 15906250893)) (node (lf 981902380672499858) (lf 1022405086275698708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974931) (lf 6789194540624220913696) (lf 974931) (lf 974931))) (node (node (lf 118208171532435) (lf 1035926879268028468) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 1026919677798498356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066955) (lf 140754334040102) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089211) (lf 990896382766727206) (lf 2089211) (lf 2089211))) (node (node (lf 14832378005) (lf 131950455947342) (lf 14832378005) (lf 14832378005)) (node (lf 9224227823600260169882) (lf 1035930175722324026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441441) (lf 990879888347234316) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162395) (lf 1153049060572987452) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 127005875314855) (lf 123155906297934) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 9372026971011221946454) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 7969714098252183502870) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 123155906617440) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1008923970718318638) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1022408384944848918) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 7305757417884556427296) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 1035927978779656246) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 9371981916323250487348) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 124809335210040) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358756543) (lf 7969840213335401267248) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282395) (lf 1035951068658057312) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 8265123232001670463546) (lf 8523341871) (lf 8523341871)) (node (lf 13134568224772871192612) (lf 5903633721598635327502) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260711) (lf 999920076709412932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 7046832169) (lf 1035951070201561184) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1022395190134030348) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 1153025968278323222) (lf 7584210991) (lf 7584210991))) (node (node (lf 1450129) (lf 8926101550) (lf 1450129) (lf 1450129)) (node (lf 12148170915) (lf 1144039658134208558) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1022418281220735008) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 990910676015448096) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707979) (lf 1008908580038639674) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655861) (lf 963870381587415094) (lf 3825655861) (lf 3825655861)) (node (lf 140202699579551) (lf 140754334236734) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326211) (lf 1153043562209460272) (lf 3326211) (lf 3326211))) (node (node (lf 122608365592727) (lf 10603823150) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228358193) (lf 123151745400908) (lf 4228358193) (lf 4228358193)) (node (lf 135805189808295) (lf 8191147080333092323342) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178809) (lf 140753059414120) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 100066161950774) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1008923970718318670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241481) (lf 6493974571253223391252) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812045835) (lf 3473789) (lf 1812045835) (lf 1812045835)) (node (lf 12550758563) (lf 981884780365135918) (lf 12550758563) (lf 12550758563)) (node (lf 16107962512) (lf 1022407284896333838) (lf 16107962512) (lf 16107962512)) (node (lf 16175194289) (lf 990899680496353306) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147925139) (lf 837768490630152197) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 9371783757939645825076) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1044959919126413348) (lf 1794139) (lf 1794139)) (node (lf 16443580601) (lf 6936768496512700645414) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805797013) (lf 126450682920965) (lf 10805797013) (lf 10805797013)) (node (lf 11584834534455804051482) (lf 9371954895824997842998) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179297) (lf 127558584336488) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326223) (lf 990899682778054716) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 1080966175754420282) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1144040757645852750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 990896381558767636) (lf 1958125) (lf 1958125))) (node (node (lf 9887797105876965343236) (lf 98966650789940) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877965000868) (lf 119852807847982) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 186922882973716) (lf 1022418280415428628) (lf 186922882973716) (lf 186922882973716)) (node (lf 679987) (lf 990888685782564896) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 1144013270459334708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796951) (lf 8265105214304626065460) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 1022424879364341808) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 25502253116) (lf 999920074696146982) (lf 25502253116) (lf 25502253116))) (node (node (lf 12684796045) (lf 981902375437156438) (lf 12684796045) (lf 12684796045)) (node (lf 4094124085) (lf 981886979388588090) (lf 4094124085) (lf 4094124085)) (node (lf 843875) (lf 990888684440387596) (lf 843875) (lf 843875)) (node (lf 3293467) (lf 990900782423916606) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 8486322021408760414342) (lf 139648580960334) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159881) (lf 9371954915616207143002) (lf 7047159881) (lf 7047159881)) (node (lf 925805) (lf 1153012774138593302) (lf 925805) (lf 925805))) (node (node (lf 2214731789) (lf 126454441500774) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 1144031961552699438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110882003) (lf 1022425977131155478) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 8560136014899087638560) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 1144014369836744758) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841239) (lf 8043618185729653817398) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 1022421581634715708) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099734106302) (lf 1153024870511509552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606352326807) (lf 1035953267547095140) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216672815) (lf 9371927876426256826426) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229092) (lf 6493974567954688507918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 1153049061109858372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253511) (lf 3441009) (lf 1253511) (lf 1253511)) (node (lf 12416524455) (lf 1080989265498603620) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 1022405085738827788) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 1153030366324899862) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127763) (lf 117656804573230) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 819754093328646196) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1022424878290599968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 140752253616160) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 1035930177802911802) (lf 10671579275) (lf 10671579275)) (node (lf 11511025036863824265240) (lf 1080963973643878454) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1144037465621479582) (lf 1022439174357893188) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3383707) (lf 8191201146618365050936) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 123155906297902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228259873) (lf 1026938369496236108) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 7010609502809062080526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 1008906382693105718) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1144031961552699470) (lf 55530505183301) (lf 55530505183301)) (node (lf 8855486620552901755048) (lf 7969714097152671875092) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 11879669901) (lf 1144014369366392878) (lf 11879669901) (lf 11879669901)) (node (lf 712787) (lf 1022424877082640398) (lf 712787) (lf 712787)) (node (lf 17248952557) (lf 140752253567002) (lf 17248952557) (lf 17248952557))) (node (node (lf 10256632912558071889926) (lf 98964972617780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 1008905279020564532) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558295504352788506) (lf 1022418281623388198) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17248755897) (lf 1153018272770555942) (lf 17248755897) (lf 17248755897))) (node (node (lf 10403094669) (lf 139646903238732) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559963) (lf 8855473083357955145782) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305049) (lf 140754334580840) (lf 15101305049) (lf 15101305049)) (node (lf 3277077) (lf 8191246184813662093372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 119857371365452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 8486484176279750525014) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 999920073488187412) (lf 1941675) (lf 1941675))) (node (node (lf 9961448974183116652550) (lf 10604290124) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1062952877964951692) (lf 139646433067054) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 52232775721043) (lf 1022435872601735188) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007267) (lf 6936804522011184791584) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 100060658843653) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 8412697181293080428596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 1044959919931719728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 7010591507102250238000) (lf 2089087) (lf 2089087))) (node (node (lf 846764701211852940) (lf 1144031962157006934) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548475) (lf 1080966172667134010) (lf 1548475) (lf 1548475)) (node (lf 1859779) (lf 1153024868095590412) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 999920076306759742) (lf 3277089) (lf 3277089)))) (node (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 2751782949) (lf 1080981568917209174) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 8855464099248444571744) (lf 15638012103) (lf 15638012103)) (node (lf 893005) (lf 7969822184643240591382) (lf 893005) (lf 893005))) (node (node (lf 10805715087) (lf 139648581034110) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 1080983764853276718) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 1044959918186889238) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 7969849211738563002400) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 102263507484730) (lf 12416393365) (lf 12416393365)) (node (lf 135801968320663) (lf 9371783759039157452854) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862875) (lf 124809335242812) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249067249) (lf 990899681972748336) (lf 17249067249) (lf 17249067249))) (node (node (lf 87421577519247) (lf 1144039658738401380) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551833759) (lf 9371954898024021098554) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 1153009475066789902) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 1044956073117417542) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253509) (lf 3391859) (lf 1253509) (lf 1253509)) (node (lf 15637749925) (lf 1144046257351671920) (lf 15637749925) (lf 15637749925)) (node (lf 1495254455082893324) (lf 1022418279878557708) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 17114734831) (lf 1044956069896192022) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 123154228576302) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8412535051706494795828) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1044959918857977888) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 6936768495413189017636) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1080966174210916410) (lf 14698111123) (lf 14698111123)) (node (lf 12416639145) (lf 8412679167994082541622) (lf 12416639145) (lf 12416639145)) (node (lf 53332690018337) (lf 1022435875957178438) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260681) (lf 990899682509619256) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 139648580960302) (lf 1318945) (lf 1318945)) (node (lf 3825606689) (lf 1008926169741606988) (lf 3825606689) (lf 3825606689)) (node (lf 13282160193960349040680) (lf 8191210130727875624974) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 8338730055520019054755) (lf 1144014371514466358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 1144034160575987790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 1153011674492731412) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 11879620749) (lf 981886979388424238) (lf 11879620749) (lf 11879620749)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 16175145137) (lf 6494001599448057430048) (lf 16175145137) (lf 16175145137))) (node (node (lf 100615985504407) (lf 981883683873701940) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 1144013269854945332) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610379350171) (lf 1022425978204897318) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153056760913395896) (lf 7010609516003201613862) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14832328845) (lf 119852807864325) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150620029098) (lf 963872580610654266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304993) (lf 5903624713299868942348) (lf 15101304993) (lf 15101304993)) (node (lf 3227927) (lf 1153040264479834172) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 56628540203047) (lf 131951999451212) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 9371954913417183887446) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958059) (lf 6493974572352735019030) (lf 1958059) (lf 1958059))) (node (node (lf 711647915559436422) (lf 117658348462166) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34637904994319) (lf 126450682937390) (lf 34637904994319) (lf 34637904994319)) (node (lf 65427317923927) (lf 140752723279892) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023651) (lf 8191183119025716002848) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 981884783251111990) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957911) (lf 8855446060660679245876) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 1022420481854636088) (lf 53332690034775) (lf 53332690034775)) (node (lf 1720444884563509310) (lf 1153022671488221232) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990895282450497676) (lf 1035947770123173978) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228341807) (lf 8412679170193105797178) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971941) (lf 1153040261258608652) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260709) (lf 990900782826569796) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335889) (lf 3309929) (lf 335889) (lf 335889)) (node (lf 3288670245) (lf 1035947771666677850) (lf 3288670245) (lf 3288670245)) (node (lf 1777865) (lf 9372026976508780085344) (lf 1777865) (lf 1777865)) (node (lf 1957999) (lf 990895282181341206) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 100064618266670) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 1080987063388209198) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 1022407286104293408) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 1153025968949411872) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 963872580610506757) (lf 14564139161) (lf 14564139161)) (node (lf 9076626847213796245654) (lf 1008906378532192310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862815) (lf 1022424880303865918) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304291786976) (lf 1153040263674527792) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 122606218076303) (lf 1144046255808168048) (lf 122606218076303) (lf 122606218076303)) (node (lf 139650796044446) (lf 8855473085556978401338) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563297027211302) (lf 8191102044336818536462) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 999920078051590232) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384593) (lf 3252619) (lf 1384593) (lf 1384593)) (node (lf 1400875) (lf 963869282075574318) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 1022425976460066828) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577312605488510992432) (lf 990879889286758426) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 126452897726510) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 837768491838160948) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1022413883442593828) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249001657) (lf 7010609514903689986084) (lf 17249001657) (lf 17249001657))) (node (node (lf 102815008776339) (lf 5235113989) (lf 102815008776339) (lf 102815008776339)) (node (lf 833265998702641304) (lf 8265123229802647207990) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 193520556818464) (lf 140752723689542) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195149) (lf 140752253812792) (lf 3195149) (lf 3195149))) (node (node (lf 10805829785) (lf 98966650339380) (lf 10805829785) (lf 10805829785)) (node (lf 1597507) (lf 1026943867054456908) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 1153040261392826382) (lf 132506789404901) (lf 132506789404901)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p37022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c741b287270e561eec4b889db075a0f041fc902d0e5d1eee6cb8d270bb23602114d1330d8a1af431d86b5045244ac3dd860d0d46173438e85cf04f2039c02280890e5635741d883ad046a244a3ddd1330c761eec4b6913584f2185435151338d7a1ad4309912788be1c6a4b6d12b0452449c3958d5d1a7a0eb41fa896d12d633ec898c0e50111449e89582290e5635741d6896d12d6449a3ddc2290d7a1ad438e8d5d1a9a0fc43dd512f81660aca895c2290d7a1cac35a8cc11aba44ac38f8d4d02ba0fcc67d512b86fa1834584c3b1075a2c22660c6bd0d6a1c6c0af871c845308a467d81ad1b2508a635a86bd04521c746a6869f07ee34f2644d04d0ee51eee34f8d3c845308a438c86132256362c6c981b3198212ac6ba8423808a108a114d12b0e4e1af431d86b50cf61a8c38d827901ce117c0af912d1b2e0a8c14e8c891a2600dc131912f0bfa216c44287bb0452089417b821106fe349c1a0905f1ace0f1c47d512f889211346c08d7500aa011404447bd90fe1ef2896c9d313ae0222895c6c50c761ad430686a3053a173a894c0db0111449e1698088a24b3fe41fc512382be022286ed0dd1fe9448624e840b0871447e1b1835b01f6054409751018e5214cc298863d2201447687b85350c921294251828d051200ca88dc1711fff0edc7ff51198fea200441c51178e4e1bbc33c874ea22b0a0c111511381c60832412c881104944460af827901ce0222887c8010fe9443622f84eaa2171f8c42bc87310ad442644a87eb220f1cf4882c6a90719440e8178886a2031b043aa50ff8c6618bc1eb8feaa1230ef484850fd893614fc28850fb91162102409c887112e204a84bc5af212d43e636d86690e7543de32086cb0a69176e21485daa1eb17cc33f50f388ba02227f9c72b1fe20e947f982f105e642fa3d3c8830f4d1dde3bb80689fe31cac323828f05223fc2878c6630e75219e433862ca1df19dc3a650ed8de21d32875c6dd0e7d42f639586cf05e20bcc85e8536a1cf1cac8738530a1d31cac29c817d0a6614c432390e78d9e0e9a3b4c7691111439632b90a8a0531dbc8539028a1c705c486d50a7a14e20ba85cc897105d40a628a85130c4642e20c5c72b031611bc814872b0522062c1d250e18cde1d0286fc6770ea540b6444888b0ff52116816881290631b7c39f476f912a22643b78769110e20c486f476b8ed6211286fc51521bb187439650938e560bac84944cb89ee132a86dc72b05d60f441d050d98e560f543aa50d78e56061c85a44f18df20d8a275c4f10d8213aa86ac6710dbe0f3c39e50d38e5a43463e990cf8db619a439e45df8b5e177a866c6570e69432e138826b0b9d218641788610a221aac31650c98ede218431650c78b6a16e412648378ed620da862c6572187153c39688870ede20bc44a9016a183222c41850bf88de42f62368032891f123c41850bba13a226a85cc6a70e7542de2db85b9006542d624e85630a6d42ce36e85510e7542c6447880f90e6203a857c17f030600ca856c67f21572224445886ca1532254853c76f110e1cb2852c6630e79428e1db82aea14316cc32e90608fa7421c44a476d8eda1f4a84fc3f1067142764408854a1370a041625099876e0e7a431c8630c59425e21485dea12b037c16a509387a20e7a848c2dd07190ae630f862b0d020ae4241508f892e1322846c49d0df2158c09584f29017202c417508b912a202e44b880aa11320bc843c897110d421643987d0a10703cc089508180a6092a3bbc8690eed41fe201843a8bc3014c2f0824ca0fb010c1358215046d0cae1a1837e86430c8435d832aa0f722143d95079893a14c283bc0f901ee1b4202dc05f00b6023c056507585ca0e7a839c12d0df204ba838c2e306b941be229848c89af1b0c36784e8899f133c26b86d0a0db01040ab8088a0b7179422b905aa0d71b54192506980a60a2412650679daa112476e506584da09ac157506388a610fa830c72b0516192282dc05320b53a6e13382631d35417e029826f011141762958648a0b7093c018843ca0b3015422b8088a0af16d439386ef0da141561bf90538daa0ca2828c18f03260ca2827c31306fd413644287baa09309ac824504b82b60832824c053042a093a000c00f00060004034842b0ee2200e4418802a08f080c2af85aaa08b1dbc821c8870e65410614582b5033e0e9281fc461011140f681d8733110e1dbc3f58875071a18a4358503b8c36187c358838d207321e444087eea06f01f428650358dd614142745033830206140195031893a1ca429b846d087540be44b87eaa05b225c41f448f8ed22262244c4890102123a815c46708ed40a636785369fdf3fbc29b502786ce0fea812c12b09d9408e1728328a04302ac11082b4a03f13dc2bc501d8b66173280dc79f10fe1e2a80cc6f90da1405e337846b0e761a9c28847ff8eda1ffa80ac45b0e35404e7fb883ea017402c3b78887200e1fb43b4889920231d0430c872ea01f2264806c88b0fd9402e3f58895071e1aa439f500985b60e32803c391200b187c3975003905e20c43b78769110e2264800c72d0c321cea7ffc28b07453ff617583e090c7222c4314ffb88061144369841e9ff31fe47fbc89711293fd624c85109fe714d436783a49fe314d47f7c4a3094a00ca7f6c40908813fae37987549fd31514233842908fd) (ReplayFast.packedGroup 6 0x22541d6896f047e24ca44ac67111661b7c11f873d139e2254329904491b338f449188d91222194c33883ad22dd23ce1d98041008622be36a9022803b22bc03580790036359c125836b008a450c4b886e721de453429e83bb07b2451c0f0856503aa388400e88ed91b6238c47e88f311da0b74371849b20790076710806b00f6007421e80790036092c4308917136b25bc4de89b505ba126c48dc6e52079245e710823f1236245a710c041007e0ea40db491b87723c8a48bc91b122e10a47964861928a251c49f893b1266194c336846b075a0a04430497180d601e400d824b008601144a7890713a627641ed897b078616b433686e3047e3c9477983ad0502170484889710bb922be74e86e7229a01040218e2107aa22ba783c041008638844864e9d8082010c4968e218daa455a6b3c6ed22a21fae496914d07ae22ba01ac045228601ac00d8079006a092c1b587eb1ace36aa70fcff907f536ae39b807705ee01e41bf83db076238f445983671ee9359e03b82f700f20dfc1d88d6711f6236c47e8653078a43426b3c3b1078e22cc1b383b71ee122ce4a28947109b194c86847eb80d601e400d803504960dac03b82f706fe08a489987e1129e0f6c48389d907863c623f0c6e7229a0eec1ec914700d601ec00e843d00ee0bdc03c837f0fc2236c47e88ed11d20d9c2148f788fc30ec439888870fc2225c4a3896f0fd61fd614090908fc322344438881112e1f843f5873312661b8c11f91548e670a04804436b8c061ba48a4403585ee01148a186ed006a0dac89987f511f625ac5848e3d0e651fd60fb8653007e010c1d88e3d21321cbc4438889112e222c3f587fb07fa0b1c15880bd04fe40244b7436b84521bb401a87f5008a450c4e98229006a1bb41b587f580ee01d4877914d03aa164c10647d1852a19221b5c3b1226622ca01ac6ed008a450c114803511f60ec41b589d3078e1ccc899896a8e6719c4022914305020b6c1c687f10fea21cc40087d11142433c4e78603229202f411c82c705890dae8a683d7119102f630186750d4500d605e91330e6638f432985ad008200fc01a8043008a19ec1d890991d3a3c1c70f8dab0e5e0504067888f111221cc445884d0ff617142f8844d22960b1c1fc836b0bf6217442f887f107a1e043bc80ad000601a2399c22922661bb4399914d1c411cce1dd8229017a44cc37683b122ca43bc1eb83b10ca616b439985f11acd1cce8b3867700ea01ec8a582950c92457424540bd845202f4376914d0ca60ec48b6873322c2180c4ec88fd12de45ce1e391718ce245be14091098e5e421e8439108a2c30ec402291611c7a45ba8b0d14b058e4534483897b077e45828b7cfbd0b823eb240cc873103145b61d886ed229a194c39988b32133434471ec3c70782238a710c3b11167241c4bd83bf22c91cce175828b21311af62a6873a817b194c1dd8e3d0c0602f447e83b1226645b44b740bd80f201ac00d8e3d0c0609341dd86530dda01d4020801704520ec4868913322ca43bc1eb80bd22ce1af413f82950e66221c44b87eb116638946e28e21057a22a2459c3b105f20e344595167808200fc00c8017038206dc28f818ca2cb194c4bd916d120d38f68b385c122960b1c1dd865300820ec48b28e3ca2db0a048b5c2db22d30e3482287eaa2cf452c16383bb0ca6010402283b11c6a459639782ff22c7224c3ff83f8a2c325ec4ec890705020b6c1c691490fe208e443989a90fa219cc16250d1a1a21cba8afc68f0c91457600b801d0aae11c28adc2f50da1454636a91509e3308fc1b38f18a2b3442c8aa515785ca0ed4194515585b20d9c19c5153a10a1fc281cd0390d614546020804305c60dd4193514f84ae348a899c03f00860a2c899514d8cee1d3a8a5c03f00861a8c31f82b0a29319d42f551478ace43ba3fcd02f0ff120be4178897107e15e28a2c6eb0a021c6a8a1c5b32285215642a8881102d450e369860d0b9944ce1db82b48d7b010c01f913284531af401f804304521914899c69f0561362e439884c90c34114430477590fe1dd40344c8980d232241114d818ca616b4193832504420ea46b3c5c51a9b1cbc693c84b11022232689c151011133ee68984fc8f37220c3cd4cdb8a16022243bc857106918ee0ad863a8d93222c43b86b08d7b08a48998d4d0d7a1ad4364871f0d3e185469e8cdb0112056c1bc8d2719f533060fe8cc10f3d349e393872b07b60fbc6b34cdb9b1634f436386bd00a2013c029805519b6328c6938d8109de0af426188ee8f2722143c94d4d890e35328a0c069015a25b43b94d4d8e5214ec6c946c98d3e1c6436480e51a9a450469e46c98e321a7c30a8d4d1a7a1b24044815d22830fdc67d46c9809e014c02886bd0d920d7c6a68d3d19b6328c6938333057a237a89fc0eb023144f689e853f0a82150c60b513da27a309c2a58c3ea27b15342a78c0ea27730642a88c32a27330ec2a28c1e981b151c2a48c0ca0f7054c096477fa0f61dfa89bc50b2257121c0444d9791021f8243cc88110f21ac23ecc88b0fb120a643f88289aeb1ec43c3c8830f0d344e4148cc190fe1ed24b8c8570fe125b6442877e922704ac1af47bb82ba18ee0718088845308a4899863b0d461eec02180451b2e344c2e08d748f77039c35a86bd0e3a09e41638cc10112417c31d86c50d7a17ac02a86530d6a)) (q (ReplayFast.packedGroup 6 0x468638d919f8daa0dfa2e6c60f0b9946761d4872ea0631064818519b81f646660a8812ca32f09f430b519585160e928c9c3b50749464613c837ea31f1dcc3e48240a31b09743ba518b813e0312778cef11ecd359e32a8d66a06340c444b5189846a0c8a8c3ce6709863ed28c2d0890e5d4376860876921b9460e20c918189ee45fe24b84aca2fb046c8bdc79b0ecd45e604f80bea2ef1b9c3a6514788d243f289fc6570e5944de8448730a14f195c853911c8187036c061511f8ed615e288ec49b222b11a42885063911e1cba827c27b0c2d41062358510a06312b440e8832a02f00bc0964fef81f604b27f4c65721a53bce27584e9094204b274ec555093a14ba6b3c4190b85205e40b88250991225e2348ff4912b1ca488e42b98ce60ae2445c72b208122162d98ef2910701bc6b34881890a44da43fc8ed223d21f63948fee8b9b16cc2e645db8dc2176a43dc05520c521d602a903090e7153c80b48718cd63fa2434c6f91d39219e360889490cb012489f485f8e4e451a31dc2790c75217601d911486570544195485184ea413a2e1c5ad0b85042e01c810a844b00ec11242278076089a111c03b044502b601b80ac815f00dc057411b8092046a08cc0490231045e0248116816f011c05b40b9808e02e205dc0470175090e02582428483012c120424580960912216c04d085910be026842e885701342154431809a10c2406c88b1019212644588488ef3225c3bc4847912e2142411c89710451d9643487648f8f21a43e347bf90d21efa3c1c8690f051e36434878c900b21a4402476390fe1d8a400c87f10b91f1643f87c48f3f21fc3cf479590fe1e523f2c8010fc91f7640087dc9043211c4104811908e2042425c87310cd20f643988708fb722043ed481d91022072416c88110951fde3fb882c90131fdc4044287907a0a1a3eac83d10bd1f3641e87d48f9320f43e447c1907a1f023d4c8850f511d8644187608f87220c3e146b190fa1ac23bdc87b0d611de643a86b08c5b219431642878f9a0a1a034c77b00d11dce3bc80688ee31dcc03447678ee201a200ac76700291d963b280148ec71d8c00a51758832195423c80ab056a08842e345c58b5a17122e3c5ad0b8d3fe602a8ff8a0f7014483d47e18e4e1f828a6c727229945262da9148a24301548904fff8e563ffa88dc72b2235437e39390dea1df1c9c87750ed8e4e43b2839c05120e5178613685e0a2df09ac84050cb8b66432a841c041210541fe02a907ea16719bc85950b58e5242d283cc72920f141d63959074a0b709c482d424d80a60932127c053049d094e0298252887b015421e444180aa110221dc055087510e602a8438887f015421f4fed80aa3fb23a8c7270ea11d3e393874e8ea71c9c3a9474d8e4e1d323aac7270ea93fae3938fea84a3014c12845338e5214ca298c7290a610e9e39583a68a6f1ca429b452f8e5214ba29ac7290a69087e2dc821e881f16dc20740c1809e0302062c04f018917be2da85ee825f0144097413180a204c209ac051026904ce02881328187013c06140bf809e02fa089c041022504b6028812c8b9f16cc2e745d38b66174a2f6c5b50bd917ae2da85ea8bd316d42f44237808608da20ec045083910860228420883f011420f439f8e560e7a1d0c72b07410e8e39583a2874b1cac1d245d18b6617422eac5b30ba924460218910a28719648a150f78e5243da863c053218d3fee0228ffa8ec31d8400a516d814619228b3c06902161e4c3b95165887a16dc20586d0a2c31b4408290faa2bb190c148828f0da2455e24f84a1006543ee32190faa29735846af8cb3895632ca87dc641015242da84ccf0f1e6a0ccc72850459da240967b883f71e9d4056017802708e140262068471004e129a7fcc40908753de635b86bf0e3525c636985b30b9e1c7413a89709e4b1b4c306871a936b26d478cc05509d53bce2dc8643046e0ac2241c46709053bc67c083f71de13a762ae90249c4337e415e8f2a92d70de44b545cd8da640542e64dab8dd613b435c871e9acf04842838d66936b1bac27589b509d9359e37584eb09da114c4dac40b08751c96204846d136a15ca391c7230d661c9266dc50919b526f60a981510e3d26d628384ee92e31c6c38e896f82be0dfa4b5c3770111245e376861506ee1c72488c071004608da476c05100a60d8a46cc6ed06f2047c1ae45dd8b5e19b437185dc9153194c8b94889a1f622222eec23f0bb9225635c84d30e3d218632990428fdb194c397436b8b6a0daa3f0c6e7229901ae7818e2d05fe3dc200ec045228608a400e91330fc201aa3f5cd97111901ae35f85b50fd601ac8a689711c7a3592035c6bf07760f6c1ec90ef228e14f40ea81e10aca38840358079218e16d469288ed10c208fc4da47eba2a223643f547e1a26600742da8045228608a43f68dab0fc225c23f6d133003a1afc2da8045228608a41d887ed11f623f43299099120e45341eb88a88fdb0ec4899801d0d7e01148a182290fda453444a897b077e45944e94895878e35923f6c01d0c86010c01f913307620ac41638045228601041dd8cbf1a220bfc1fc87fb111622243f6872f0e66194c4b5424b88d63fd201ac03f00860ad200ec045228608a401a801d22661cdc035801b00f238f446c915104960f6c1b58f2b112a23ec47188fd0ca622ce1d690d0912b) (q (ReplayFast.packedGroup 6 0x1b7424d9002a41f483c88e5365a37e1cea9b1c49b26b5176e2d785daa6c3053c097535f8d9e146c2948ff1074d4d768448516a6b71cb49acd08920814d5e4179040a6ab0b643728778a6a73d4c1f48f4aa6a300b4840534f8ac21d529a6c15102654d2e447883d0cf942f629b846f21794d2624e84e88d7b1b7435e53478a523fca9a2c6ed24754d0e32e82b2a683119c23f4fcd8be219f271dcfcd1c763f8a409c8130e5948ee395923aa67f155483c533d878a1cf299dc73d0c4a0e3299cc2eb073d4cde33b90eca66b473420e840309d14cce6c588348b87170c998c47310232044427532f8aae1d32996c45d08454cae3008720a653206423f47f98ff20fe2993c2e30da14c9637b86d0a647085484053218d860c8a98fc6c307494c7611a865d055d4c6e0ae931981ca083298bcff70e794c56174810f06494c4e15b82b304560a3401953118d821c82987c6ed06ea41c2986c3af0e5d4c2e11082aea61317647f3530782b21432905c65d24154c1697f8153025e41ec269834f0e014c0e30a801d01114c062488603087d4bfe07e80ff0e031c3438086d0a5fb0b0c12052fb85fe088a97cc13125ef03fc07e86d08f1f10ac404878ea5eb054c26d812ea427484c30b52f385ce0bb41bf52f185e20a3c1d247cb8bb2090c21888090f954bbe3cd8116a5db1a4c975c6870c914ba618b8112a5cf1b5c2ea52e590121e92971c6790ea94b863b987cd059d4b7e1e383bf07862d5a8d0c46108be021c04291a0a5bb117c7af52db81ce124a96cc45f23de143296bc0e109214b5616a92d3810e020c286525181064942968c11700220902967c789259b25b405652cb875605a2964c2d504f209ec39152c784f20b52962c1730a614b0e22b843ea58319ec24452bf81da4a3a95ec1a905614aee043807f09214ae633d92b78aea122295ac1ad056542b632790aca56711243ba52b188a613aa957c0e709224ab604382d4a05b409c81692ab8c9e4aa61d8872ea4fb0b8c93e52a78c6a191c157436184c200ec024813d0eed0d661b086c306b14a96012841c8ef7215c3bd52a382021b42950c0db01814a7e10b82368f33165c286431f84ee00b483b831f00cf172411b406580ca018403382230f821e643c2929d8216002c056529b8da6173a94cc34b067e1b42833c78101593b562e5841e814302840604ed3a0ce3b5c2258ed3088e3b54201844308394a5e3e187b8a52b1f043cc5067a52a110c76e9067089a4a5c769525f8216497c08c52978806107294ac7131dbd4a4e077816b02324a463cf87aaa51f023c056816b0f4e1df2946c09701aa02fa883cff7205e441a945c6cd0d7e0d7a944d28710961fc444e9106a50f1a9435692858e7a403c1c65283851646541db82e505e20acc15a928184e608da856d0ad0e5949fe16c8367060549f6376835aa4f704ec93880ef24f31e2c3cf8118a1e701148795277893a13b293ac6190e7940e681c8732a4e703bc08b5271812602e270ec039007a00ec70e526f868604ca936c7730faa17f2935d15709d949a61088222a4cf1cac1759018a4cb0a2c1d15263892e12ba930c10b24bf1e4c3ce48238fb60c122bdc8230af549761318776a4b70bac1e9923d247d49661d083a30d8618fc3a7525785d60f4c1d052558caa48b2929c2db07560e3a928c07d05a9493e20584a6a49b11a423c52338dda48ca925c0fb025d208e411883ea4931a9c3118510a48f0dd491a524585160edc1cf5243913e2244920c7410c321cb291fc6f307a61d3a91ec63f074d48ee17586d0a38b13d48e252338daa48ca91cc3af0e6548de3388740a46b0b8c835523386ea1c7a918c2e306ea0c8a90cc3d305d61bcc90c874ea45f1264289522d8832171a915c235065148a61f09206a44f0ed483a5207876a481a813c3b1204d489613982d4a4470e6436851898dae4622910c72d0fa61cfa90fd15d0749487637a86d0a3771b4c8dd46278c4e144290dc6571801486631f83a703420e7a90bc6e70ea1485604b8032a4271ba42f7521185b248228fec2dd23f9483e32b9184a41b0534096520b846a173a85dd0bb0bb9442e8858338a41316bc3718878a40f0b941d0520588d611a45f452038c361cb2900c779110d47fe3ba878a8997125c26551fd85b22c328fdc647056547e616e838ea3ef054c09951f584de09428f9c6b30d761d3c31f839ea3e3188439d4fd589863f528f7c07d092547b61728324a32b0edc8ca42ab855619228f5c14f025947a611a91e78cba1752809c17d1fe515f636e84f70e7e404c2be51e585160e7a8f1c2e50da1478627b8731111215f28efc7690e594776329872ca3b7028406251d9851641d28ebc22b055d475624c9002a3a7056c04451d1884a13a28ddc6e92375472e36e84f7239615f28e7c6010e354736203841ca38f1bbc33c874ca007437480185111132471a8e5c841107e1da47fb9000a3933fdc28891c78c461cea8e2c5f10e35470e2f884250bd146ee30091baa38320dc28951bb8bd217b431790cb237642028dfc7d30e5d46f64108890a37708542e751b9880610e28dbd13f223f447c44851b58e5e46ce881838ea363195427b8497083212b423991af901e207a8d6c6ef0c121c6c33c86ef08aa118c2f451ab8ca6430a8d4c2712101469e0ab837ea34b086c8404e3b895638ea8d1d0c10a21) (ReplayFast.packedGroup 6 0x1c5c7a7406380c6019c72880e9022e1e743c993d505ee042a9eac255005a08dc32e901d0bc71164a2045c986ea34ac696831f1c46095401682370b963d0c38c84ab1e8d019e12a8d2b1a5a178c2e48f35068e0d2c787825d04ae3d340338ef68b93178c9ea8d2b1a5a096c13082691e1e3bdc7a683570b91178e12a94471e6a05442f1837ea88f0954016825b288b420478745c98b924bdaa21c71125ed4f5607985e301fa41aa2f1d4451e9a4f5412a8d2b1a5a178c1a386f71e1e019c12b8ef68bc74f5407f8d2b1a5a178c787825728863bda2f1c151288a3d349ea80f301fa09546958d2d0bc6019c82a5445a7aa03fc6958d2d04c609a477b8f3528871ba418c53d584aa00b4a218f4d04ba09a478793d51e69510e6958d2d28861b5497b544381e603f435987030649019e07f802d25ee0c640335441805e50f2a1fc08d015950f6255841d1e8550ee2018451083950e622f850ca86f116c2865435811e02ba660c13b19820462a19c27d011150c61a3942f84de0dfaa16c1c9041950ae04680c9017150a630686590d45509e97b812ea84b0d3c1aa86d08fc31d5c3f0542388aa10e21a2c0f303c604ba19dc34506761b4246bc6f30ea1235646b88d501114ace02692b2a84300640108088a83f085c17a4017802e007c044431986320c24368541583b6505294ec96d2539507622f80e50915506e202841ea8331b2442985dea82f117c26a843886370c2411b409d82260c2c18d86d08137026c04e8648a82b1364925541388be054c26c850c9dab117476a5411858602da216c4010bb210b2925c1532495503e01f80dd0111503622f940b8b46124aa04c3ab077e1cca892c6df078a0d9c892873ca80f101c210540583b6492aa01c4c30231500607682ff021517262e4907ca7ff054c26c812ea7fb00c411b53fb807604fc024844f24b94fe609d80ef1982045a9fbc4df01fe04ba9fac0fb20f540de0409036844f095c1088226a07f039c81f53f3849a4fc601480c0a7df00f42258776a7db116420e53eb812602da9f4c84910a54f9e832824c9a5334a469583f71a7d34a61f983f51a514f9604f90b6a7c7032c93d53dd8c864f729f0c37527394f7e028805325154d5e24c93569a07340c51883bd143d340e1e083c514193406039806d092532be6818d011a7e0c0465753dd856a4a0415953db994e051467953cf85fa050c085514f827203ac08b4d0fa79e453c68753d9860249a29ebc149028232da9eac347049d4f4e06793d1811e02b2940c5b30b724a02681cd0319620bec6544d0385fa0bfc68153cf84c6097467e53cd807a00ec6834c89842232229e5c7750ee21e0494ec79325394f2601c803d19694f1e18b939ca78b025c0604d37a78a34dc12c8d22a78b099c12e8d14a7871e8408c53c18d3e465a3bfc0cf011e02b43bf81fca73b16cc2dc939ca77f170467753bd827604629ddc04d0092333a9dcc6bf0d9616d42db843b09dd4ede2d985b904ee08da9dacd73095636229d9c53f0936144a9d8c5b30b6e107a442c07500fe03840738884a75f16cc2da9197209e352a9d5d3ab19c14eb63ea8772a757176467853a9a01a0e328acc6e30786177411f9158a74f343c65e82ff1a910d760e5835ca74b35241fb8d36a74734042e08d42a74333d46a383f71a694e7e070848aa24f1afc35b8461224d06162a88a46830306140c090b6a73b09d411b513b8b820c0a6bdc737227a44ea6a5ccf91a960fdc69d4cd59af636142618cd4a73709b4126539984fa0dfa9cbc5b30b6a02140418616a72b20e4887838ea727118434f92daa72305ec0bb8032a4171b5c905538d8a9a150c5de53879776151c5e3435180920d446e54ca38cba4072492c15309b604c21a8c3510daa012c6f08ca3068e37b41a8804d1bfa420c6e293871bfe3fec369870d1bf641f44928e04a70f420c6e284ab1bf60d440268ffb1bf9328e1a8804d1bfa328c7fd8dfa99474e1c6e2804d1bfa328c26d9389895637fa9c3c351270b1b548414df98806107a651cca31bfe01346fe804b1bc2416c6fc9389026137e61a880f31b8a01346fe8ffb095637ea651c04d1bfa012c6f0905b1c0a0d440a9813101e61b547fd87110da637146fd8ded20fa24966ec82ff0b8224921a8c04b1bc201346fe8ca3194237e40a984db08aa0d44098802f25ee179c21e435180a20d5c1a883470e3a17948b24df9a70a375c0258de1009a37f49c39381009637840268dfd194632846fc802f005a03f4127938f010e10f26fcc14f009637840268dfd19463284098812d271e073410d8df9049e09b41378de907d637b29c3c04b270e37829c2c04d1bfa328c650938d271e4e140268dfd00964e046f0538f89c2139c368538d809637849c6804d1bfa0d4410d9381049d4e36136826f1bd20fdc6f6538b8f661e4c0855385809637840268dfd270e416c9c2938982a21c8a9c3c357068e1c7a9c2c13120b600b4391938384de093a9c0c5e50bce1c6a841c14d21054dfe1618f0ea6fb09b413d85eca6f70bc4147839ea35317bc8d485e8a6f31bfc38586d0a2bf1a648af537793d215244f7537580a2013c0fa5371830e42f49b85373a6de0e929b8c18726de0e9a85ec6cf21794dbe323828f052221f228cc49b0a314db61e98fea8b8710642e1536b8dbe1cf29b4c78d0f594d9e376835ca007)))) (q (q (ReplayFast.packedGroup 6 0x504a934c25724d122163188884a7bb18c49ee527d82ae4ba2937c37524f9176e33585da9bf3054493748658272219242fc6f110bd0d46023835088a311446fc53c581aa4f12a55c45b27614b8e37792e2a3d31b5c8f451b988a246e2319c4531ff108a63198228a2df08548b7507f88a241fa8d4c6ef235152a61d582c90ff1529e1d882c922c64aaaa52c3d32671528e854936aa8d30ba4a3454a1a37e4daaa4fc16323291fe61df87f928115276887949b91261cc2a30c6e728c1526610081ff0111525e817838ca92b50ec2f445158a9e1452a49c6190c3e4a12a48c6f70bdd523e306920aa24709e4891548d89ba04c2a45d2f12101522636487df0671521e1a384d3026152160f280c2a907021c0429081005a04c28b6c049027e1dd2050c0d9018202848b654818dd217a2a3fc05300660924096547d81b651ee0ef9178a8f3140427554778b9608da980c07d0a0e4c02a3ac62f0c7e0abaa39c04501c20224012841ea8e31bac279546f82b205740e0503f84f640fa052c0a7014a1922a36c0e5092551ae865824ca8d30b9c019546781c20702a32c0db0915062643e81890065518e32b846908e544c60a79130a8c31d5c87751e38e56478aa2fd19520c251760bc8175216d516e2338472a15742ac3405451859219faa27c6b90d821c7a433c4eb0dd6219c274544b8b6e16d436586bf09d25116229843aa8872964527854b14c5406e93880ef203550f62d786612191303ea1e8a470ace303aa1ec55f0ab6290aa0ec8a10e81505e116821ea64b42dc7fd84030da20bc401952ef911e362c2e35099a7ee501429a4f45893a15842974d2b8c9e4c32086c28d015102be2b2875080cf05441a1812c80c734ac69680631ca2019ca258f4680cf018c72880f32879018e6958d2d00c604e409e813f1c463cd4a268f4680c74c947a380630dfa3d3a031c0671e6a02bc9928f47022a018c0748d2b1a5a043413882770e1a426477b90771c460bfc2c6c36f25de1f9a086c0af005e021c08684b50872019c08684b5015e021c04193251e8e3d142638f4b0b1a04342638f4b00ce12d4057808701064c947a387090a1a163c822458d8e3a16342864067a64a019a951c10325454c9608684c31e8a00bc0578087289d04360868ea9264a510c7115325a64a043475493ef8b4a5072086c10d1bc602bc03f802701813d0e1088240821b032c07480af00fe021c6608575091502be03180e9005e02bc0798e5100925114754813b28ba378c065810d1e8e516c0708dad006e4fbc7a29417277a1e843bb844527da3d0aa0bc4b5098e3d2c2c59036a7df511475480af01ea3a0c0868f4728be51746f180f31ca203a401794171e96513c93dc093019604ec93d92930a823302086d45f288a3aa4a2e8de3019602bc0798e510276012403180e9005e04347a293ed1e864fbc3d09450821b5114754945d1bc6032c05780f31ca204ec024806301d2500c22387a10eee4fbc01b8f431b5a0384086545fa88a3aa4a2e8de3019602bc0798e510276012403180e908a6117c22c8f451e8e3d0ca0193ef0f41517605780db28ba36b40d88f48a8bb02bca2d8f47021a3d0c0798e51288a3aa409d804900c603a401780cf27de1e8408c9403096a511c7a2545b804200640ac945988be0222086c0af08b20434a10545788aa0222a2ac77128a725b49e954518232513e25a8438a89b1c143889076a88b02bca21c1a71e914c969928f46a87b388c992c02f09563d0c22c943c92df079494645e389c6511a057c0af1e8e388c2f184ab1e85178e0578f470bc6388a415c777105613f22fbc02f27d9105e3bb87b703f902be01392a11c464c94754896f1e8a00bc22a9443288a3d3401c806301d2008400c8de3008e032c057808902a6057c7288f35083a3d0c22687670eee1e6c3cb811706ce042a057c0af0b2e3d22057d44d1ca203846d6808d0196011c01784550072018c0748439087612d42eb93bd0f461e743d087d512da1ddc0578417258217daa26c455289300bc26d843892df510ca228f4d1c4600e4031845f12de394407d81531d06508406380db2566378c3da878b24e2512423e94131e9525be9928ea912de031c06780cb1b5a4f146f1496f9c4651147a68449009a510c01c806312dd512e7a787090dfa4bda4b7c7670f3603a408b832d009a018ca228f4d0892510c71180390eee1e5c074810b05ee0d9c4b78f34a89315d49928ea903fa510e7118139028a050c7288f4728863cd2992c45f2649510e6958d2d0e0a510a20bc4430b76105c20f8f42a88b388c01794451e8e12aca208f42a88b118c38c8713264a411215bc463281d0ab61568637056d4c960ae80e528410c7e972842e80c7018c79a82691e9a098477b825b1e1e09546958d2d288a03e418f86b3264951160318f3504b63c3c12a802d288a093280dd01b022d51160318f3504c23bdc1348f4d005a0954a228601046d503e0ae940ea88b018c174906aa64b00b4840824d05de4c92031c0630e2a3d3a031c06304aa00b47a6825d28894e2e9c581fca88f114c21c406380c63bdc12b8f0f0692098c7a68d2b1a5a1c3c38c90771e8e388c2558f43005e510622e841c8b93117420f40638dda34b469582ef0b92018c368802d04aa0c64369823680c70cb435c80f91c46018c033c0671e8d4f56651823680cf) (q (ReplayFast.packedGroup 6 0x125ca9a55a58c521ab41c64761aa220b343b055a38a72193c14383ad0e5e221c8178759152e0b74aa48163267e2b3cad0c4971235538e3ac828729c6567e1df89f6a9c7538c32782870eb227dca578a0a8ec311cc3b08476ab3b193ca88946308ee0b343b0c413015a1d843be54e3ab3a193c14383ad0e5e223c84283810eb20f7c4fb926f05020b2433394e2a45b0884916559d8eb20a1c1d6864f0e5e221c50f902f21220a044fb559ba4fe0fe4accc221058e0ac2acbc59d1f0d49de28086eb24ed5656aca85870b2a3b2aacacecd0b423e82ac6c11504720d8a143c2870eb25632ac9c4bf10f152ee2a5824a850f52ec14355918dda1b541ba8720ab1f00fc02081b8a9771d64a5d54f1970e0f0c56c54bb87760edc88d94bb29e14c4635c9310a3270b948c942878b221d64143958d8c9e1cb4447883d2afa2aa2ac4c41928b50a1e143864f0e5a223c41e87592b11562e0c394e6ab13193ca86957d15b1561e1ba9231231208849168c50ab0b104480e5583a99a489a143c7592b020a1c5545561901e4c2e20c9462850f0a1cac0864f0e5a221c85c875905d646540b18f37156d1e16225882a850f0a1cac086838eb22ada1fec22124fd0a1eac0864f0e5a224c3ff888f107a203c3ac85752b0a0a1c1fc83fd2ac2051c0fe87b510021a04a3186830cc2106420a82690bf10a1e327872d110e2234447880f1b160b2c16682871ace2aa4163888721723cdc0b19583076e22343ed8a9715ce49fc145865d26150a1e163846921723cdc24c864f28c611dc20c84150156023c9e887810f0a20042fc943d04fe0a1c109920916ae2e541db9342ab0b1d64ac083b10c9e1cb444390b91e6e058cac1caa91ffe533454355818c9e1cb4abfc88f107a55f616486670d0155eea6691d8aaf31aec3618720a15742ac397557788ce212aabac673109555ce1b38304aae3014c02a85eeaadf191c15847c784821f1c3d0552d893254b2a86c3b72a1955b62348476aad705f4a645569876e52daab3c21506bd559610a824c8ba319742e855638a7205f499f5561819e1a043118476aa1b14e40be950caabf00f401b847a9aeb35d40fe555da4c2045aaadc0ed02154e2e07681412715556601c803d0961555e16b83a6a9df0f4ca7755358b5e54d28adc02f0062456a117c17329b6156411785330c6a4b9aaaac46f08da51a4019822b064548c636a9230aaa71bfc04e51afa35e12c2aa8c107095d553e1df82810721553642b85daaa9712ac7735549877a47e2408c8112499551e3fc8aecaa8b05cc2ac8530aa8716bc335884aaa831274368553f8aaa4d22281c50302c154f62ae812b03dd54ee17780328bdb1bdc2f655398a2e18ac1c855378cca19f2a9ac6e110f1533e17394ceaa6719e437785eaaa6303d4089552f88b61072a96c46b0a2d533e14494cea9db53b40c6552b808600fc15654418ff60fe2973d2e72882173aa94d1e92882482aa93c02f03195496951818ca4571b5c915552387ea0f9c76c552187ea3ce2a8fc46708f154760cb82b4aa37065ca8cc3170559545e07d8066aa2b0bac9225513847245528ecc3b323b154463328680aa1f14e4a86536fa6de42f41d2550d8a6214cc36786470749542e1d3863f0c8e1d543608536aa1316bc371823f2911541e7a48f3907e63aba7b5c4192a0e3cde24c84690a2d3ae67b58f3707ea3ae2a83d3330b8d10162028420aa0b199c33f55038c021ba42f55501845e00caa7fc40508390e861f083a0a9fb1b4c30091bb0ba750ec2e947d98fb21feaa7dc159022553e6137824c90d718f429b4847908e21aaa7bc4990a2d53d6028804f03e5439e87386470a6553ce6298c450a9630baa78c9f70786287aa77d3390c7e3faa756cf4707d23ab2a76c02b094d53ae0b894e6a9d3061c2ac936f217a0e9aa73c2eb07a20e9aa72c3c526d5468e35e849b0a9a468c44c47e386720b1484287e2a9c708e416253218d664c828ebc28923ad4dce0c39372a9c303cc09754df8dbe3fdc817873d0c4a4242a6ec7ed110e40bc7fb8653236a0e4435486250e79171632985c4a17f1b3c17490bf0a6d536e2ac94d98a72535a9c6c6672719535ea68939129ab14c429984a529a711bc01954d1894611b429751a98062102c8d454cf8456087aa66c3e107b6532e0b894c985ca4652a63d4c70d9e14baa63c5330a5e1ae4251832304564e42a62c65b29870a2c15754a5a47e18fca5254c1875a0a043f69103212152fe3ac86e70e9d52f61d6872f110e40bc1e086df212218948df5497910e1894a4b54bb85164ce2a5cc457087143d616490f4a96f14e480954b585d60e92a59c1730a6d52c62d28722a37f46fc39e512b890a44aaa57d30d220648e2a56c5f30bb9528e1759194a83316bca0c53038c264c0a90fc72b243d1c962068724a943193ca5154518c9e5282980c45f2601163609e858c813b055c04e47cb88921f2a2bec5470af94576395915ca2cb01548b247f987561fe29c6c64f28a149ee077927a998303bc6605387a71a4e1a9a3c51b268d4a1e3109286a35319e48d4536b8cc64daaa43c153290d51ce22c9472a2630144898540182865002216c44d0859500e09f9402a7b3095c9ec53f382761dfa06cc0d927e544d632d9134a5f7098497d548d82a65232a3bc27728ed0c6e13a831a868b05341a254138b16) (ReplayFast.packedGroup 6 0x55d2b13c6f32c4b15ac3a856238c7e0acab10c65b0561587e367953b08da14da93ad2750e59534ea6894d30a5d58760bd846f0a6d586e32d82b28bbf19a42ef56198a9a294ab0bd083036d1cce1d78732ac2b0b6c900930cac2706ec0e080990319036613680d8ac230bacb07c17d2329583637c849d0256158c276553b85da54ea83cc17320f157eeafd95bd02e65802b05c0cb03f958261e0900aac0f3d14b02c63d2b79580eae195bd072e580631e95f4abff061c83c55fd8de21b42afdc3d92b8541e62b19078aa030f7c7dc52e7aa024b9a186c30d0da157e629781a10a6d57de70f90ceabeb12742b08536abe7191c29a55f180860104194534f8de24d3aa70c14d29c157be1e395d6abdb224489f54958cea17fca4a901cabd70eb41d88b06abd338e47f084ab1f95579ea048ae0abcb1a0c8ca55e38a9e092aaf0d4932979577e2a691d4abaf19c439e51498dee45220c2c18514a54cee33895d6a62f198c32791bea50f4c5c443448f891e4102358c7ef250d18a631486b110f2443c943c89b267518a63149286abbb57245eb83c71541576e1e389eeabb307cc0f7809f0181575e3378abc8e67527439955d594d6296c2a78a46aba73e7c7c884ab1c59574622b84eaab9f13b4275849f0875573615a821527cd572e9e281ecab930f041df8ae0ab8f032c9fc520782fa481aae2c5651fd5570e37885610ea14ab604092acab831bcc1eb80aeab7f14f48e355bd8ac243b2addc6f307ae4532a85c56507aa061ca8550d98de2159c86c55b9892e246a7f5c3d71fd556de22c8422aabb03ac09c955ca2f745ec08c55b5882247a2ad9c171140556ae0ae820c86e70b8c0888373064956a633c85e8aa0b0b24a8255a388b6108aad0c5670ea920be2a0882f112d540602280430ba94b9ea8092e688f30f5423c559d83ee06daac7c3d52235561e2a0824aa0631264818541988525062ac2c3f31db105963ae8164aa7b2074256550382ae044aa7ecb3b29d3502456c54e3a8122ada916c6f912251f7639887dd112542fe35f82eb07a2539c0c188ed02fe42da341c17107c112fe14583b72126298a23cc171240d0e260698267082d05960b2875908f22f8c1c48b49075a1cc4443902f0d050e260b2875908f212fc1c4491b875a0ef416e891a92a340bcad244bf97c60eb46058731111e221c81789511736362c32b84be92a31b541d6872913ba277caa483bd02c6241462386eb0aaa127429b894d845e242632086d0920b0b74ad0447987121d640b2847890770f44a744761889e20aa23cc9dd13be55a21c4c75902ca302c3ac81650cae1cb4443902f07122d2423c8be30d075024576447982ca1d6462a86570e5a221c85c8f3702c611e41dd8ffe8aa753f4631447982ca1d641c48b4918aa195c396888721723cdc0b1857529460ec432b872d110e42e479b88930ffe22343ed888f101e11a424c8b9b204e0b641b3927f24120fe4182822118ca034c08494fd03fa318c3d9841912da4f4c23c438982ca1d6432b872d111e362c1c484bf85c60dd41dc9189246248b4631438982ca1d6462a86570e5a221c85c8f3702c653245f183ad205e2e6c848828115d90a1e37586d505ca45748c9422f85ce42fa0b2c2870eb2193c1d6872f111e221c817816529c605cc29c85590a661194446822f097e0eec1c4863d0406563c83c880f2b462a1c55b890b159e0b6ca6d95a72b622bac57382492a0512fe0b985390ab2080c0f881ef21064f140dc422f8c9e0eb4817853902e61564299846507122adc32783ad0a7205cc2ac853308ca0e244a681730a72156429886b90406563ca68890b045e2b9a1c4c3bf0502199cad2884a82cb0e243ac828702ca0efc55b43898c9e0a1c1d6872f111e20f40b283890d06188c164868087130594143875907120e4e1408ab687130eb4327872f110e40bcad2888f1096199c55b4167820e06e20b2c2870eb2538c0b3895102ca0efc1dd82030c9e0eb43978887072642e41c48f3715b10e4e81790b9150e0b6c1c981632a7a2b6456794bb1585059632783ad0e5e221c81781650c5611a41c682db1675059632783ad0e5e221c817888f101e15d4ac3828105060a14ad88a8705b6494c32783ad0e5e221c85c888d103a223c41e880f15b224144848ae70cba126444b81650ec21b4c81e883b0aa6569c25f8aeb095a1804ac25587a05e5694327838d10960b6c3338a8692a3059c14387592b0e0efc4a8846915b125461ba83bf0c9e0eb4397888f129a2542acbc3b92311561e0b382e30c9e0a1c1d6872f111e362c3ac959708d20ee4ac35597850e0eb4327872f110e059c4478759129a56741409596ab3b40bcad2884b0cce565e1ba895185c60ee48c48ae6929b203c32795b082cf0a1c3ac8167077a0efc54b41678eb20a1c1d6864f0e5e221c81795ab217256a4446881d111e20f440785752b4a565cad9894d12a22e1c57e8499112e059c0b282db10f20e34141959d2b6a2e54369883b0aa6569c25f8b99095a18042088ca2907720ec3b1841308e556d6327872f2ac3558444755b3875a0b74327872f110e40bc84882810c9e1cbc44687db111e2a1c56c927f09320884904956115d653f45735597850e0eb43ac83b9299a565aad8c41908e556bea3486d0ab5b05243bf55ab8c5611a48488b86ab53552479b8b86ab4f))) (q (ReplayFast.packedGroup 6 0xeb4a49c3c12926591ca4b872ea2731b540218041064d43be0b891928ec744f489c46d788de1b5a2e9c6ef0cf256a42e985ea8eb71d6c87740598f2a1d8c02c810aae6f2854ac38a10ae6b012c64456df8ca60a04b6f57338eb64532a92c6532a495cc64358754ae5f115c21d572d87ee1602b8bd7171acd5cae446913eae531a8c073848aae4f09fca7357258a723a72b91d60d211a115443a57218a92151c5d6571f875a0f048df571d883244fc8de917eae3715245d75719958a154455d57179a4e44fab8ac3cf2c655c4e7fb90d4a39342e48e4571182c648a2b87c3c713d957ce29c95f2ae1b19bc3388a9aabe705f4af9919290630f14418570b910e5c268178ff72e0f0f0488257058ce20f1c3a057038fa61d02931c4f724c55c061e290cf145956367fa8837248544163a0873f0c4a4412266d58d09995bfe1409574adfb55848ee56fba30a092ab66c75b2d995be63ad855f21dd5bde24c841909614986075813924c15bd62a790e08fd31efc3f456f38d5246d2a6ec3c129b95bc632684192d035a0489f56efad3212b2aefc6dd2bbd5bb63318740add712649ad56e98e5a222480f56e7aafe44fab72d2ad01ce1232b71c2dd241135366a68d66acef17ccb3b56e18c9a0eb4abf87ecadbf16b4aba888f23b95b7624c854126b55536aa68834adab5b543aa56db8dbe5782b6cd5c50aca21aab6bd5c50aca5b560b9886aada7061ca6456d1abda3cdab67c54b26b51a5634a86488bbf013402585dead9b19dc99756cb87820eb439e96c98fa61cc2b63c66f0a9e1cea5ecc46b17b15b161ea855f0ea15b0e2af96bcad83223c41e938cad7f1b4c33b86e70b994eb69d685fa954b193cabe4a2d954a28b2b59c45508795aa61649666acaf1bac3905111a1ca490c39f88370d4e595a2e6c6590c1a50a479285cd22221c72a92c72d111215fa897c65b225d50ce0529524a3a303ec5f0c09f03192f7e230943297b319bc8d14bd38aca51825e5d0b3113e1dac5e0c545203d2ed62a2857509ee3f7c5d3d0370c4d2c2e2a386dd21e12a965528887227e2e9a552caa517a62c2c5f091d117821b742a38ff72d521cea585c6e716162f7c3ab95bb28c22ed4325865317b218349058970976b47445e0853d0aca2ed49b18bca954b2a94b5956bd87ae235a552caa517c25aee2af9460ad5b152c8534aa5974e44fc4438ff723a22f0436e8aa4a3a35ab45ec91d117a61bac28096b32d6b1d7479256ada3a22f4c32996bd17c22ed486196b4a3a32e9c8e88be10ace5aea8e8cbb5218a2f2c2b1849d0a92119c32b96ad0dd61cb444791b7103213d48e8847e843b087417a46c985b21b22b5ed66b2d655aeea3096b2ad73150cb5bc74121ba226299ec6df26792a96af78aa4ad6b59245e556658a025992b59cbdf16172e9c3288aa505922ed4233966710da20343b4847308222c2ab58c461232d5abe1b394a6961747749558bd923d22c2ab56d6ad17be199c55256ad954a19c45f096ab8ace5182b54c67115495a9e37387549913095c64452d18f3e1f1496856a5811a02dab51c133025a1bac97b56a18e22134c368569f9ebe5a7671284ab1eb15a6e1f78f749023359c20c8810ad3312ac2395697822606dab4ac7650f5a05a2af2d5e5248957b641b95ecad27171469391dcad23112ca31520f8a96483a802c3ad20095a3e234884aad1b126c48d5005a01a1da48029090a26b0b4489a50038a86400aaa2c5392a89594e36e9652a90f1ca490e45df8db6177a93bc55524ed42fe32190be81ff03fca43431b842e0c6a992c05526495a2e32a95888c5b482431648338c7a14ba313c45f0915186e24c86270e5e186c30e8832ab531bbcad456898c364c32b43c3d90ea15a1623e8a42acf70214b3d45d3a2de174ab41c499092e30ea7a2cff91e895a06447880f28b559fe03e848aacfb31849058b46acf701f42465679a2061fd2b3bc6610cf959d6049929289af1c9c37886d109e6135c0a992f7025959ae3ad966aace742e4ac35671820e06eab37c13924bd59b60b981ecacd7156c99b525f81d6497ab34c2810719599e3289510accb1bc427584532b9d46ce1d691b30e6116c60b185b0acc70eac18156618ca21a02b2fc6630cf959762a19220aaef195cabb565b8b5a1954338828110951d0e2a490e0891f1d0c2a7848eacb3113c3ba56578a864452b2ac5490af11d0e337854f0e85594e33785510e85578616e83cb2bc10a8631a863d0d450a4e14982a10c91594618b81c0ac9f03d4a7d477b8b5e1dec2ee564d90ae177237ac6050dea19d421ac4350bd1592e84181ecac9314e483c5639884a11fa2d8d63903790b7e2d882df0ef14d0e1459342ac03053409852e7ac0256f236bc6d725cd591ea4991beac8b126431056438502194c8b4521d8b6a4872b1fc0212c7d58ae07e8134a50f196c35152758cea58aa310d2750c361884943872ca8a3198ca2856418c9e1cb2b1fc06f022558f613c906cac7716b490091dc9047208c4465639815611da90ec49d243944d613a94752269470e233867d238611fa313c88d110e21e485c8626ac6f0544098562b8cb258aab1ac461091558ce33194a0ac630a04b1452758d9221e444c888d24e958be16d8306a50b0f343388281250958b624e9266906721e44198510ac5717fc35156298ce6119c864557588d6) (q (ReplayFast.packedGroup 6 0x5d9622c93b0aec716cc4eb89d30c7219043668631075a517c5ee575d858e0d944ee863106ea5d84bae86a100395d8635f86cd0b6624bc4eb88ed07620eec8b1d1630fd95d764ee86a127cd5d2ea2e83a4a7cf449c073896aa51716d42dc939b25150d761dc835ca77f4efc66f435dab220dd435b86bf0d9a16d42dc8325064605641ae8273053e4f9c169824d01e602241ad8505068a5d2ca70435d8d9a1adc192954706ba4c54bacc1a3031e43eabaad75f06bd4ebe0da81a927414e5e09281e321f543de2dc85b721ed27762d985b5272e5ac49cb89dd0d7e1adcbaa93af02ca1c6a9d7c717275e3652baac3770d7e1b3436285b30b6a1adc63081651b2a3de4284850122ca35fc2ec90c71a49598e16d966293bb1d7c4ee5571995a12ac69749dda72e16cc2da96b1272e36547bc89dd0b6a16cc9d78c6106ea2d144eb89d327c2344427a92ab111a2074442896b0a0a310c24b95a705f212ba9d7d3e11a221704a558d72a72f1afc36686b72eaa4e5cbac950f0e3e55c4231835b06be5d749d7975f839a0832baec6bf0d6e1c7c23185a5275d5d6e35f86cb0d9a1b1435b81cd038e4582bacc5b30b6a5d5e040807f0c2d5cbe2da85b72e5d43de9c890f686bb057406b86bf0d9a08340e8835caeab1afc35b871d0e42168c3af574b83b243eab98c1af05615b5636686bf06b60e5cba583dea7cf190c31885b50b724f9aaa3cd2919d2339c1f88ce293bf0ed419149dd93ba551c5f189df2bff18e432086cd0c62517aaa3c6bf0d9a1adcaa3950f2bfe55c438f835b06be118c9d781cd14ed4f9e9f3928aabff1afc35b871caa8f57fc1ba9546ac0b34342e08d6ca8ab33bc63e8cdd019e0504a2a554796920d941639546abff56649f089df13ba1b2c32186cd0c6216e42db82b1033a02c40d78033020a049453b559986ea190c318939d055d4f9607d93e4aae31afc2d985b50d6e09c438f952988c6185aa87c1650ebd539e22f84908c0b1be41e99480886b181421a54d58c6e18fc35154818ab61d42a38c2910306539a894c45f2251512632790c2a1fb157487e80db03e547f67b291fd1f714cde0188249087547f61f78eeea1d305c4874519d878e529a8bac65d0c024a6a87ec55d2bb143a61e882eb05160e9a411c8230e5d406618a837e934f54ec80c485590e221542ed49698c2618540444925924a25660368073091924964ac804f124a269c4b4895d00a2168c2d290e912fa43144b2966d116943a602a895d00a61d6c37793370de628b44b0893508523cb411f88e4934f24944d3897d28c215d468049a78aea01bc039850d124a13d487489650a8615e44d3895ca1d324944e5c05500a21274a3849c98de212744d249a788d601540288841107e43047fb904121fa21cc24a896112fa1bc4279492580e601b4492848a8ddf19e43779570924b257445a855f0aba15644be896117b22592431d4d12066535242cc6032901212622a94491249203636f83c522a91f9640687e510922164ab18862934b014402a84f290c729dc53485491499216642487e514ee295c2a88a4c909320343f288490a7a277c0c389dd2e61212640681870a7a21249ba9371134a152487489c8909320340c3853d1092543c40683d107760ea439888871fee2164aff886311a72dec86a8acc90c71b742a895d715812166406853910930f440c3853d109222643b488631392272c42c4863830e14f42a489a7134a21669b783a90e612126424854916de4354560484995be43545c6480d8fca2f8c4068bd50a922eda406c7e517c62edc2a88a2f2c922f0a3f2d6d511a60f543f28bd5176e15145e186f107ae2d5424e83bb17525d4c32b897712ea18d4323846d2b5e2c348fe836707621cbc447888d1126203c3ed87ff20560c0c1fc80ab2b311f9639b81652daa234c1ea97550fca2f0cb0290b48fcb5b5446983d5154e14f48e38a2d07760f5c5aa8ba90cae2edc233823f0dc616bc339897712ea425c4298859101a21243b488630fca09fc8aa8b0d0daa08bc37389090e9a128c317952917b646748ba575582e6234a2e9c6d30c02174aba9c1732169234e517853d11a623440be9731876e4dbab6ad6d52e625d4c0be974eaea72934ba9853d21d229a2ba9c54514ad5cc651796d58a7a5cc437396d4ae6314f4a8587370d8212743a88bc3176e15140b28bd4aa17061ca8586c30d9e5cc273dc4bd098639eaa2bc3f507de3e32906c0f32419427e02a94568edb19cc16e83bd0dca08fc84b885310b240343b687e50fea427c84d575182fa3ffaba7d5f50c7a4d3a43bc877212d5d360a894049c573e3c71584ab1f35522616c836729115d2e1ad81d906bd5c8e2ab94d882cf02ac0b35487ae46521c85a846f2c3d1ac63ed86b0a12f1b8484b55af8daa1ca4320846f2b5d242639489090a6d253636a8729093a1584378894d2be918a624b86dd0c515d2636085290e991b5e25184a50c6a1b5ab29d00f2ca55d1e24c887892a30efc7aa46ad8e5e223c44389512dfd11ee35586a50d5a40f223ac47b0c3a11d2ba2c6572ad95d0e05982acae275c4c4434d27a27e349c92a5741a22e0932b9fc64f0e5d20e641b889f1072443cb83573d8bde17ac20494b8851f0bc414783a6a12f19ac84b451588d61452b9dc3c3294d5ce604c8032ac8f194c86955418e525502a4bc6af0d4e) (ReplayFast.packedGroup 6 0x16e49c14d2588a6342e2da85b7087534266b485c11a1132c64ed85c90c624f9c31c86a3053a039c13c835d0d7e46842d98f7902be344489649db8b921afc35b89db0e3632c49e393e70c8618c435082ae9963276c4ee86cd0b661adc69283291962342c6c38d07196a0c0482ac92d075a517a6c3c5c11951342e1d88b449953342c2558ca89a4b4f9c3508d249aff31f464084ab18d134964ed835d273a32c469983e7299a452a4edc71702be27749f385c906ba1afc31c86310b6a16e42db86a3234209e4073824f2842005c00e8033213e276c65ecd250bb235fa4eec5c91b2a1c5c2e48d7106ba361c65e96b1010a5cbc65e835d2d6202141bf80730b92361c6b889dd062e51ca4eec35d06fe190c366863120aa277415a4cbd8c8618c413a8279055e17246c38d710c8618c413c82750562172425581af19795ac62e48d711b0e4f9c1ae96b12daa5cbe80c9472adab1724b9756b18b6a0d742dc824f0b92348cb6a96b12e5f055ca3956b1ad620dfab6ac35d0b6a55c2b58c6310c8600d404482d32ece0abaab8c95313b608fc48553e7a7ce4e7418b85c92ae235c465e96d51b2955c69f3939d0626010c2da95712a1e356c1d697630be6276c9e08a2caae316ccab88c630832302aa2cc0e728b155c6a878d72a8e712ac65e53e7aa1e4f9a688cd951ae6170468853e7a7ce16d41ae85b904f2093c2e485b31b2a35cc6888d250b8231845ca823f15cd4efe9df8cf6a7cf17242d98d951ae6344469d85c118c60b24573417f82fe060c85b45c98b6616d42e496b09aab190c31882b4996335546a984ab196134ceab88d32a783190c366974a8b9316cc2db86130e2a172420f827d090e16d41ae85b9049e1c64b9793c120da4ed2655c4ab19554f061ae85b500a2254c4ed890b277208fc4db8d21198e130c68f51598b6616d423093c0a15f0744825488586ba190c36685b90b6e241c54b890b077a2aa485783a68b9351cc4428ae10b921c5438c835d07c245649f38acea8e7172438a871906ba2e3c1f0915927ce2df2442c5c90e2a1c642da835d0b7209f412785f107b60f844428d25047e456462293e789ee36228acc71908c24ee40f3944a910b0d7432185b521de22122e4c5c922b21c541ae8643244e4b7c6b251598b921c541ae8643152e489c55483bd1ac917261ae827d06fe055c38c87150b6e16cc2e493b4910b2d0462e8ae122b22e3a408c3f51aa50d769f3835d110a2044a39559987620eb458754738362363a4eec03f0162043c85b488593ba4f9c44285b306ee0de4a3949dda7ce22141ae89dd0c7218c44088cbd1ae2566415186a32dab1c5c2558d86ab334f9c01f888506ba35641d883ad06ea517e31c86410d9a18c4587892f28bd2046acc888504fa4f9c055803f06ba277432086cb0b660de430981b5033a02cc29a896b225a270c4cc865310215666b6a9599110935363298d4ca76b4ed465f56d58d3e27729f3c88506ea18c432193e113ba0ac416383652ec24c0e3508631003a4f9a4bec3790e2a4c0a442c88512f94f7e321863105614af605882b4910b16d42dc88852736221494593df0d7e18e432086430d9a18c41ad81cd257a0f7c01a945ea57b4a2c0e6819329460f7a442c885257a4eae3188643055d4af644292bca74b09c4126539780fe020c1064cff82ba1c7a673c0e5260522164ee89d312fa169444249d38d7e1adc390869b0e3d25f64ee835d13a61afc35b897d0e3a1a849d249d399ee25f634f869b1a950d764ee86bf0b6a1adc2f8897d0e421c7427a875d13a61a8467f939706ba31744428ce719c60fc43f688910ed61602442c04308be4f7c35f86cd01ca0574044826b2eaa0d6a1aec9dd0d6e17c435f87210e3a1d749cb804327be0d7422f86bf0d9a16cc2dc823720fa2214041835b06be42fcbaf93aaa72f1afc2f886b70e42117c4ee871d0d421b342d9976b20fa0d7c85f86bf0d9a0d7c1ad81f700864f7c2da95471a2a0aa4b6a939714e95dae35f85f10d6e277438e86a10d9a5dac698c3b9064934566a283f71a62176468a4d459a2e17646a2576b83ee0c74aa357678086190c31882b3046203840444cff99fe1afc2f8897d0d6e277438e86a10c8618c415792bd8c8618c495e4cff93ba1afc35b85f112fa1c7435089d30e4252ac9d193bf07ee33fc2e08d2ea17f16d42db84db0879428e67e85c11a3934a62da85b92735274e4be85b313ba1afc35b85f10e3a1d7462c89d30e4213d435090a3217e2f741d6976b1a525d9c2c04d298a7a190436581f71a524e84afc853aaed713d4bb4c5792ecf2104baec7690e61428e2d98a7092fb18c4bae93e12ed2190c851897d007e0ac2851c6430c621fb41d482ae92fb5d741ba93e1110e40bcbb386310c8624bc4859409214625f2bb3d76706ea22144b55767aed24774bb497671482293c447880f2d155d9e4ee86390c6217c4bae845908a61a8c38b875d06ea5da41b290bf111e203c3299767184e56246015767910e42e444687db0d7e190436585b52ece2c7c5d58beb18120ec416d95872b4e44ec5fe8bf51aa6158cafc5767911a2074447880f2d165bf420c9181183e5d9c60b57698be218c44ee86392eba1a8c35f85b313a6275c1ba875d0e2e2d1462c83b10e62221c44890b90ed622144b584531856561c5e08a7118a2310cbb3c5632691))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd43c58d19192e4fac15e82bf1a3a357c1a0945e9a3300e4677814101a61dd43da803f020e1b2c36685b90b6e013c04b8033020a25bc6b781fd0aee35ac38b8d72997b03b465e4d17834235b268ac1a927b2354a67bc26f218d1f9e3bb87a1229d1ee63ce87e70f72517a3f3c7e7199a03ac67b879d08be114c68a8d6a99ef1f9c666879d01d61afc36686c50b6a1adc67b8d6b2772459468ad4031ad133de3f38ccd0f3a057c43284b50f8635bc665c58b0a1932ae22186bf0d9a1b142da86b71ad6111c9dc8caa99130324b5247e9878a2a523f3cd731a3a1f9c697825902a2012c01c87151ae233dc3f48771018e034c0668cef192e16a4544c1cb04191fa60a287171ad51f9e6b982791a3a012c01c87151a2a35c438b825d1ad605143b880c706b91f0e25a85b50b6e13042638d6b2d6635a23dcc347065a453c666436f809609743b841378096012468e83471999006609b836f065a0ccc1988d19199a357c00c80210f7257fc1ec47b9839a072c6af89d5192d0dbe3dc8d070422096c544836f0fd2088a3dcc2731ae6038c1aec6a105a904de6b987e70f7204dc0a3814b027a33bc6b58ccd0b4e0144079835d0396444a3dcc7b91912332c12d804b1a2e0a7c63e80370ee21d9c4b687c3048200340564d178096341c9e68211231d322666587e70082096c02586410c860cb41998331199a357c02880f3241a42dc68c81e303b202a46778c9719ba0a7c0a38c8927d64f348ff4ccb8b6616d42218d731996110c6b88ca901ce1a84a054c898196033c64b8c7d03c6025c06380be8fcf0d9419287e70666333465a8d0705fe050c9e4804b0f7235cc6448d158b6616d42218cf7199635c267bc4431952112485f8d68864b1b3435b829d064a4a023f3ccb50286096c683821105fe09043e187e706dd335e075916695130bdc9408d0705fe345a3dcc25b19ae341c1088cf71a5e34543dc8cef0f862a241208ccd06ce346407980fb196a3374a0087970f7e49a268cc32d06660cc46668d5f029e073409647b99a2a33bc3dc8cd71a0e084493492fb1a2f0bec65a81a51aa534561f980cf1aa60a8c63e4cd799ae34bc67bc0d301a20fc46778c7d19cf06a46a94cd786ca1b3435b829d053e4a046a98c7d064a0fcc1f280c919de35cc6af8c9702aa16a40e89112999709ec34e8616997b05040854cb1a8be093c6a18cad87ee34ba655d1651ad12a2612d8333048127661e28a8893ab16d42dc82c304a634724a9c0cb01a6324a442c6430c624af21aec0412eb10c1666480f3195905fe0bf830507860c141dd888513ed05fe1ae8a9706ba253c4a983050776190c36692df074e05fc50f4305860a0d744ea894f12a60ea46584305860a356c182835d1aca0edc1ed430586ba16d44ea8b990b662e544ec85f1197a0ea432987ed111e20f418282c70d3a32ac5cd43058c8618c41ae85b313aa2e544ec85f1197a0ea43f6888f1b16171411082b1060a4eba65ec9d913aa17c41ae85b5173216cc5ca969304424eac163869d1736198485649d993b20d744ea894f12a64f041ae89d516ae0eb41ed8d4e93b30d744ea85b5173216cc5ca8cbd0be62e6c3ae8b8f0d7e0c1435b872109ea16dc1d487ed11221dac2c089d920920a7468a8455087527661ae89d50b6a2e642d98b95197a17cc5cd86bf060a1adc39086a108be276265ec35d13aa16cc5ca8cbd07521fb44478d8b0b8a0884665835d0b662e5418286cd0d6e4e9c6c08afc999706cc6c74cbd86ba27544a789531ab232c61d693c116ad27763188ce6849f16d42dc826d049d276e89c892c813f01042dc85b7013e03d401949d98c8616cc31885b7056206d420f960493ab27541db89d893ab27541ae89d9060a0f6c6a0836707722a1a4ecc9dd1a9e27641ae83da93b327741828d3f13b60d744ec8367125a4f024ecc6cd0c860e9469f89db0b6a1adc89c8323064a05fc82489d893b7014402989da93bb27741d890549957198433f4c45998e335c2ec8cce93bb275448586cd13aa190c4ee83a5075a2aa24eec3050d9a44e41d6945d1551276690689da93ab16d41ae85b904a627641ed8d1b0b6608fc63094c113a9276636691950b6a16e41ae8253060a276468b8d1b07c20e5c0e38d1907e633824ecc35d0b6a55c411f89d928b9276e66583331a312756516823f15511f7624d86e5240117ee042808706fd17266788ce10bb233da27dccbd1b290c1618293b108b20c12254c65325de4772182c9db060a0c4c9ce430593b60ea41b2835d0b6617ec5ca84a9020e0c545a282d90fba0c12254ccb10e2e32c41ae85b30bf62e542da8c6113aa517c2e48d0f279a276c1d489dd27ce19ec0b28c59195232ac27d8cb709521cc42fe888d10b6482482682d9188913ee25584fb197249b40fd81ad194d32ae6548cb51ad605146b6926d03f606b46774ca9889a113c6b54c45988a32a41138cab1a41311668382271a3917ee65885b513ba0d74a2f90a313b6515480c8d251a12176422493e70cf61afc365871702ca361c62e8d6b09ee31142fd84ef05ee05441bf501982ae40622fdc35d28be428c2e48d0f0e2e17ec6c3885b1a0e41349345455a8e627741ae945f2146349468485c90c624f9c31c82790d4611240258d0f279a276c38b8d87196a58140da81a1035a5152a39c9dd13b606ccb02545f8b6a) (ReplayFast.packedGroup 6 0xe9c5168a6d03ca1d543e18ae2802b033c04b8c6d060a032c6338d2918e631d46438d2518fe176402780c700321afc31c86430d9a16cc2da959d053a31c42e08015139e32d485b8c7b074e28b453681e5024a1d5466e8b90802b025c06783050196319c6948c7318e2084400c8c75190e170463480ed1a4a31fc2ec840100ae018401e85b30b6a022c00a876514da20243d681e5085a10bc0b5854b1909201e2608118812f032c04b8807060a31d40638ccf04f20d7465048078196025c6928c9900320c1463a8c9f0b660a7c64785c1007e031c2da845f100e322c6978c910bb22744891928b192a0ccc5c8480788be006406580971a4a3264200830518ea327c2d9829f191e170401f8061018e1afc2da805102a602241368c910bb230a4698939f091a504c3ad8807193a05fc2a8842e9a63018402f87d50bf134be029824f22464a2a684c30124bd332600c84111a1217648514097812e031c0604cb583c602fa63ac4611969254e200842a8f8f1f1c08b430581a61b2c366895318ea013c04b803f216e0c1408a8d35033e06c408243059992026436686b70d7e1b2c4b78909009e00fc04b90b7060a041c00c84111a6634d42cb853a9a4311243bb4d179a6e0a7c6874c7d9a2e31f49dd4d1f8b6616d44e98616934b01444d24019aeca006263ac0d3019e31d268ec1490276334268bc04d0096347a606cc0d1af134566ba93ea99df09f48364cdd879605fa66ac5492ba9333e35f86b70e4132d62d985b50d3e413a63ec34728bd30366c184c319a5237e24b84b08f870f340bf4599981a35ea09bccd5026e12f42608cce826f35dc2638cd08133014407d809881eb04643d287f709f900666b680f5003232d40d38cef026e05246b585991ae504de00c8cb5034e33bc0d88c7d033633749e9896d0f66033c07a857503f903d600c8cb500821f0c07a88df1ad632b468a814d01e6138c6b4804d088e35b40cd81a7036233746778c7d21f6052401b80cf03ca4f4c09687810eea35cc09b8d43278e0d1c38a8d0e9a2b03d446f8d078d7e1b2c666c4ef08a64ee2657c0cf198132b635f86cb192f014402a84ee93ab03bc08c48df81ea1f0c26c88de91db0564a1c40f5803232d407a94e111bf33346b68019196a066c0d38cdd195a33ba07ac7c3003232d402086410c8603d4028814d01e6073ca0281e703ca42dc6778d5f015206bc1f48d5281eb333407a8caf19b903d63e18019196a010435f86cd01ea027c0b781e1216e325c6af805311da34744ea833511bd32be00c8cb5195e069c6b64cb1809e4852657ccef1ada32b609d80ef003232d40d981b11aa631f404793d30f021df43cf87bd0f4e045c0b4832d07560fcc6588d431a3a4f1c9348d0699571a8496d49a581e642da3e1cd6d003232d43e181a719de35cc38b8d4303660fcc6a947c3934a35bc00c8cb51ad615dc3e149a5803232d44d28d6b0336069c0d88cdd19de56b463e409f809e027a654c5b50b6e11024d2c019196a1afc365845f02b214344d287c3003232d40d88c7d02b2117c28684b50336337402080cf19823334079908321f644a41bd8d43028e1dfa3e1c1a719dd1ee64b693d0813316e42db803f2e7101964b68ce68033026408386cd0d6e34c404c8d43003233bc656806519ba03b404c8d4302861ee408587970f7e041c1928d070b6a16e49cd92691a39006604c8d43028616d42dc87c300324e6c68e47c380ca337407680991a86050c3dc810b0f2e1e0c69787c319ce31f23e1cd2f0132350c0d483f11aa51ee60328cdd0132350c09b8143020e00e42d985b50b7216dc17f82fd1a0e354c1928237276e0aa469780871ae231f406893d10f024acc65540658132041c36686b70f72019419387c327b901960328cef0f72026408386430c620c94408c19305651f0e0328d148f7301940c88cee80cb02646a18143020e019406980cf019634bc63e8c97064a00fc0ce804f28fa4f946578d6f199a1f0c92f40658132350c0a180390b6a16e41f983f71aa634bc14e819d2736341c63e8d1d05fe08440329734826f16cc2da825504d209946b88d2f0d3e118430b409981321ee467781371ada34bc0d088108f7304dc0ca8d6c813304dc3dc8793195231f401f8099053e06746838d53060206446778141021603a407590b700a23332654c7b912da345c654943f192d32a668b8ca9026e1ee46908cef02824a72690d1590d7e1adc0ad81c52226169468cc5a90e35345e0738137019e03246778c97038a45e268ac19319dd32a617b939d1a0e0c046a98d17026f32a43dc896d19ba04dc63e80ed0f2634540854ca98f7225b466e813718fa339c6548d2e9a2b01749e84ce781a24f42654cca919de0bdc072815b19ba04dc63e87b912da09e41bf93d10192325c027930305a932a666e813718fa514c3dc413799ba03b409b87b90f26339c677814102160bdc9ce8d071952346412f82631a5e45646b84ca98b6a16dc2218ca90e3235c42248cab887635a2654c0e1007e35ac6548cab088e35c40a88d6904fa416209bc04b026e517c68e4ce79a2a339c07687b90f26042c17b8301273a341a68ac15b01c200fc3dc904d028a04e46b58ccd08be417c8988d1d04ea34546834d1999ba03b43dc879319de050408582f7273a341c1808d531a320a8c6974d1999de050466e803901a6)) (q (ReplayFast.packedGroup 6 0x6c42c801d125922de1df94ae90b3006c00e89970762006c03c807700ea01ec0229143225a194c397888f101e5a2c4d4401d8eae0072405d68b1016561a425ccfb03f9170e16d928486bb0ebc8b9401b91ce0f1c1ae884b116e21642e188e300365904b19888712823fdcb76853d2a1922de00d90c52c6624ea42cc01b0cc6528449f484b86ba006c33d893910b251421aec5c306ba43a445b435da1ca170c00d864f0cc65bb485290cf0d4a1b7445d88bf135e212c1ae48bf8516562c45f484ba27e223c23496d11096058cb9348bb8b860bac196801b21d2233445d88c3218a30a245dc72b243a22ec36996f11191170e2e188e791ce006c4ed88fb2de223a22e1c01b0b8623f4b8a893291fb006c32788f68b87006c32785c311ef0eb48b945c38b86006c89f888f107a0b24b33895a8b87006c3278957079a45c4a5783a90b862452471c01b00ea01ec33d88db8aea124a42cc3a900ea01e416a952a808319d442c401d8cb6007201ac54f2df5006e020803511c6236c1e3867100f2006c840804522860dac4a289470ca61b6c426971f07623c1c49948e391fa45444808887205e3fdc71e892b11c60eb4882865b003a1d74474854911ed24ae7fb8e3d0ce21d044958281075a441a495c95b0cb6152400e875d12cd240602291431202248e1d887309203477449148fd8cb644ca468c6db2bdd010601a890112960104443902f22a224ac021897521d22342021c3cd2471010689f8992806b00d403a807905aa31fc6458974806b010403c801b065a42041b588fd008a450c47d8653078a31fc86888e307520a2c32d80348083011486a88990ed244fc4e79143122a1b540208043131a31fc3f689570752408a4e7d0d51136365c33883cf00f2006c19690810dbe323432989cf047e2032646c3b1237d273e022914306d6273a645c3b72a552e4616c8b90990f57b444b4c858cae461444b4c838fa65902640c36522c531fe36f83ad2bc1276e021804513b531ee16e916898f3203463bc23906d531ce37486030e3531c61e2963298db198c327936498d70be42584c6989563f1a633c46923453116024917c985322ec874893a972316b443c4513a72a144a571c64f2dd5249e327892694db3b8caa58e1893b71b4c8f34949925a0b8c4ed49278a8a5ba2486c429211d23b604680c9259e5a923e1c20303dd172616d86570b911dee37c86d505c655022e4c3af2369170e36a82e32be110b602980510d9e1b041b1435d9186153445f434581b641ba10cd08122de086415842ef85de0412192d0f9063f1f4c8ee43058dc61dea02bc6550b8500fe00a8057007e330c0d58cd2824b006420893b4807f015c01f8015034606c467a403f80ae005401f8191033e33d201fc30500ae00fc00a805d018e006420886cb0d9a0414092831f194e323407580cd19c6117c14f8c751a5e337c9df8ce1064a06d4674830102164a541134325802a33d218fc6cb0d9a0414182805700ba05740d581a9063e03342d2845f0a1a12d469a829f1972355c6848d0c863f06ac0928c9a860b015c18281ab012f360c04b8cb8860b0054127ccf3012e329a092c03f0b7216dc658409789560062045c4111a65015e00a86430c62015c068808b19c64ad469a408b812e022c0638c751ef2027e13c835c812f31d4667808b8116015c06880c9018e117c04b809f192634940ae86bf0d9608340e9831e813f015c06480c70116025c04f845f1a15027e092824f1a5209e463a845f05aa1a8404f8344849f049463a928b049e31141828325068b327c64c85d919210c1612786cd0b66010c89c830519923514491836712890c1636691390082010c69193a71a920ccc486412598ea117c36685b30b6a34a4092928b060a0c940218041139e44e44a38927274e006420885c121464e8c1998cc4864b013c63a845f0d7e1adc3dd871d0d424aea18fc4f30a190c1694580190b6616d46458c9f1922325419989491722251c2e087bb04e6323a092c27908be0b543508ca1013f18c4027801d2245025e22f808b00ae034400a80c719c612443508cf88117005404585a50b2e33d2045c6bf0d96333402b80151952025c0458cc30b3e334a04bccf30b3e360a045c0d1002a00642d985b50116338c6788c751a52130c2e48bf108323102045c5a90b3e364202bc01518de015c00c841127de35fa02bc01518de069c641401580c2006406780cb060a025c6338c751a52321c6398d2518fe10042ec801518d6027c63680ef00ae022c21792e52779022e6928c7f096a131c2618c851902162c4764057812e033c00a8c6b00c2032c63383051a5231cc63a8c871a4a31fc2ec80570032100402780c70d9a16d435b8c690116130c640845f22460c9463b8327251631c417f833315f1027e00c8d2518fe100404f947d18d23214263808b863e219200ac0cf012e0c1463a8c870196319c6948c731a4a31fc2ec8057009e4f9400a4057803216cc2da80430116273a00ac097019e0c140658c671a5231cc63a8c871a4a31fc2ec804f00321afc36586430d9a16cc2da8c6d002a01040a6805718f20e94516838318f6078c1a2948509d244a41398a6d011717046384057812e033c18280cb18ce34a46398c75190e349463f85d9003216cc2da829d18e2170402b81e314d9015e35f86390c861b342d985b518f6) (q (ReplayFast.packedGroup 6 0x263c18388a707520eb446f88a311e255ac4bc916b12e62384691895491e3228c01e8019121e195c8b090d307760f1490389310ef6257a46fc963123a0b9492289850776195c46f90d31381237e01e801900721b9c4cf8ca122ae12548d748a7807a00e44538731111a221c40e902f0966556446f84f522fa525c0b28919123a48cc49e87f511e1246629c897f20fe458c4c08dbb1335229e01e8039114e237c40e9170914f1cc4446881d2ab2125448c88a7135a24743758d45876a351248cd5632be62462183c3b122e200ec01c8306a2fb258c4af85390a02458ca1d897ea2e32234398490fa2e2228e4519023121d45c6ab58954a2d71b9cb664dbb8cae455c4cad0b10e5d25fe01e8dbb1f1d24de4528f25216e1b64376897f132a24dc1e2848ea2d30f1486742078e460de41bb8ff0840b08141038088a2cf41dca7d516586ca1c8a8b0d161103a5caa8b1c6eb2a7d458601e803911bd457601d8039075e58ba6ddc037007a00e46dd81af1c65456624c9558860f20743ed95590d5e0c1a8abc037007a547a40fc4992ab2207c4078037007a195c9265151807600f42e3498f931e44fc447880f131e00dc01e8474a2730ec41d68afea26703bc0b45131857e32d2896c3332ab923ce0a881cd11e544ae9ec83010f7e1e5c08549a584a2094c0438031087519ae37084290cd6152c235849b102e11fa00dc01b134944a600d9128a247006cbad511180364f0287bc01b21ed25a600d8968929b006c4a650fb80365c8a87ac01b2b5d42fe00d9498a13f006c84f49a78036269a85ec01b290d218e00d8862a027006c80950b780365afa2e6c01b0b9942be00d9370a147006c9b7508f803654ea819c01b2065417e00d94d2a0b3006cb0f5055803655a2143c01b050d414600d94d89077006c41d504f80365552826c01b29ad08be00d822ea07f006ca6d5023803652da7f9c01b26e53fc600d912a9f8f006ca634f6b803644c27a1c01b28fd3c1e00d94688313006c0c44e3d8036448a70cc01b2649377600d93909b3f006c81f4181803606026cac01b26bd361e00d90bc9b03006c9a34d7f8036487a6bdc01b24d535ce00d91569ae3006c8ae4d6f803645826b6c01b21f525ae00d896a99b7006c66d47bb80361eea31dc01b0c75220600d88809ad7006c7f84895803622526b4c01b1fe5359600d90b690fb006c43e4d5f8036417a6acc01b20b100ce00d80328113006c0444d538036196c98945c5831e039436a81c7032617146a9875728c21b9c38e871b0b1e412a6a9c1c70326491c1f045c580361b540e392470b8a25a41be815d20d6329c36183dd0eae1c7a2e2c1c7248e353c30686030be2007c010806f041a1d746a9822107c259ac46788cb117a17144604d53838e22bc66683dd031a1b0c9974d4f8cee0f826a4c0a708e1351600d93c11941350e39395fc9a8309448fa82710e4534fe30f86252e061cb269bd7032e7d34ce33c824c9a63006ca2c4d2f8a7e4d8a02cc03900b1348e32b96e69a3f1bacb504d15875e45aa689c03b2e691d8e2ba8762976b12d45da4d0b8a864442684c55b2cc932763268c9c929752ac4a54cfb88c2347a678c6532979335639b8cd499d3035c8574ce18c7a5cf266fc6551ed533762a391ca999b1b54828410b8272042a664c0ed279d254e222895292030b944804cc584ae3d0a464c6e7119132d606593ea99631bc4a4044358cea10d2655c3d52a150dce36a8372994f1b548f64ca18daa478a64fc6d526290c8e36a8322939315844e446b58d6a1adc35c86b30139327633090f499371964a4a4c998772546a64ac3c529bd324e3ae94b09923142c98047cb84ba1f2a647c65128b509ee00d846304f61eea085c0eb0215322e1a39198801f04e407584c7001e4f0a640ced107da3dc2614c769201a0b6c986861f07192f7eb89913e96171b74a4949df8d661ae427749db878e22b24e7c05500a212744d7c6eb09dd26a644b93331acd265eb2087d316150d3e1a786d0825f079c09743278daa0c9a4c9c09301961e443c987870f4e1ecc938816b0a8207f24c6c70b0dfe4bda4bdc0d7209525d60a893f7253204b409984e525ed259e66a95d50a82298a4adc01b17bd255e0658d14801f1e3440280b9001e10aa4a7c26f02ae0c2c1bf494b82b2116c2868705289a027424f841c92931bb439049478df213a4277812b0add251600d86c10e36513c13e91d292831544528493f8dfe1c2c951493b88be32aa49cc0cf286924ce01c80371b3d24b6332883d1032470a495c4670cca11fa48ac2bf057a3c9a483cde51bba0aec6fa45c58b8a4fa42ed49018daa277a47ec8fd1dbe0fac76048fd87ee5a6a47dc151233e5a8a479c34306561b54b5148e983b2545a194c03b24b90ba636a82e90651239e09f811891c71fcc88788371126145c466c61d0e6901ee00d807a90b3006c073807ba07e448c38e40798cb2183494d407785864bf400680ba80eb006c0288d12808b4614a7b401d8c5e18fc15a401b8036007403a807905aa238c42c401b8036216403b8075008a01e403d91e9225a233416388e3877254aa466c01b120e23344bd83bf075a216417b88e319022522471c8cd003625ec48394c1129d2336479885891931d64b6248c3ad824aaa45fc4972831216603a807b10b2123245dc1a11ec90f261e494ae90b3) (ReplayFast.packedGroup 6 0x4e460ae942c9b9301246e44d3388b653fa435c45b23991f4610a8d3287330a943e84395872a1b3431c8909072e5a9a1cac7270da20e541cc886b2d4d245648a8906854f41f41af4297852e0a9c32453738c62190c15951fb8c6a47ea708c62f2c451d163a28e108557115421f429985320aaa9b8c5ad0b5e318200bd421002e06321a6d5a9069a1354971536f8c6a55ba9b6c0b303714d96726812b26c54d7e327934b2e7d4cce014935ea64b4f5494f9332a18f0cf486386d09b9301346e44e11a64a381c09e8e10a6c700aca93533187361b421a6d53320ae086c1a682f49e134cc413082691e114d7e016818ca2b704146b24e4d8b6e456a704c0491c991d160a08e08872b1c9c3a283950da14d760598088a68f029401953338b721b4257cc5d915f13936026804b1c994cc677e82631ef9371e0248dc6a653014c13680889513035c0a78a889b8f011c6e353258286050409c8e40a62b0e0c7aa531380a602226e7ceb51b433d3c1f98f3e864309cc13c83209b37366c6e780c91b414c0e0658cc0a2e31bb48b84e09828e04ec70440d5809e03540444d9b819e032c6cd5301a162518a97ec2090416022297dcf3f1d6a0fb47aa5045858e41141fa83f11d814b460a092d0a5df05449774be183be2f82977c347026137260238dc89b3303340688d98823703ac08d52e5857e23b2968c1450272391a705c13b0292382a690c04d1a41472e32e901d8da64072597cb2f23954b3e26d81530a193cf60d182b2923b247456c43cf9e7a2d3c1e78a9e9e7b0f2c1e68a8e9e372f3c1de8b8686ab0d54a464ebf9d7e3ac41f88ecc9e2b1b5418886d091e70734479872b0e4e0f72786cf151e1a099c12c8f1a9e1b3c54786825d1e793c5612d826904ca3c5278ecf1d04b23cfa95ec3432c6d29fe5818b33079a29fa95dca0f079e279a44fc499113d1f1e15e87c6869f134c1a7400f88fa003a95ac13b0272383a959c20b1ab133fe8258cff04194a763a681d50e9d4a5613082651df54a2e60a82c915710ce61f98338a50b116424945cd8da6173285bc757216d49ae2d5925f82b603944ad525d8b661974324430d8daa0c3285dd0bb21a9493636e85470e7d44a60279128a49300e49e5524181c2178622c848a8b97039c34f84610919117610a85e108ba172ca0d8292a43f03ac9de521d82ba1432585c2db07562c2a90ac51f03d5481e540856513c1480616d82dd15f947fe563854d15a12de636f86db0dba2de28f7caef05ba2bfa8f6c2db23d9470e5e2853f179d47068e091c314d547b616c8b50a3cf014c1388088860b0b6418251e389ea54f23b1c5750ec5474e33386650cc22afa597cb2f0a86151c5964b2f966a153459751cb96822cec29f8b32a387586452d51c1a382298c29f8a58a383151c2a18a50a35f1bac8d751bd83ae06da8d7d5d10e35459636f8338909f17c48b24185830a15242a38a429043165c3134599a27a16623b1ccd50a8629122ccc5990ec6313a259c419109e2084259519f8b821134936519996ae0b64587518f875e5b6a8c2c49d1a8545f624c9488a2e31b541ba871ca2c30f4c46b439185020f341c8515985b60eac1c6515188da43d2444c57f11121cd28a4c3d30fc1451e9948834a19701f41bf506785c60dd41935063a10209bc138871ca063106499892549fd7432c840462985b618a27e6c08523dd36ee8538baa9aeb195c8c2914680b319a4b6540098512505a003c08f02d1001613c82750559000e0048007000a000c02c9066985f03249e84c2d806e03443bb40f5827e03d2614c3af185129d6077816a947b014c10a904c938316cc36986d0913f227c2a191c0935b43a4a5186db02fa297c36d81630d4e257c51e49ab8a86227c39f8741106e49224cfc9a9238a40c24cdc65d253526461718322931f00e40a080d30ecd1f1e12c92d10f1602dc005800d0f8d262e0ac9436930b03246ba8c88930309cc191497f8dd21804369871c913f227c4488543248125e6229946492e71abc1c74963822a132a3e1c451280e568c2744435927a10d429e850f0a9e53cc62e8a7521d228b43e183bb15d619cc14083ad08f6302432b968f20c51f0e8748a2d02560eb43e191372a5924f649e89628f87058c3e1493d8a7a3fac33b96bd086a24f44b9854b0eb2308a4b9c3d70eb230f456e8c5b21d204ac327930f145a22dc59e4963886a24f429e86f314ce27cc3ad8a730c9e1d6490b8a4b07760f4c2a58a2d14aa52bc2809233140d1ab61df86ac92bf11a49ae913e92ab02ac0dc493d8a7a471c33c8feb26da1d5c3ac8a691452243c4f746ad875a1ab221ac53d0a8210d449e8679238e3fac9b689e91446243c3ab8a4c927b14f421a8541157e292c7f590e90cee28b4616890f875a243a21ac4350a861504617493784d6559221ac91d0a82150c2ba853d227a293c8748bb9077e04ac4d586f7075a1ccc4878b2b186210d4123893702c642fc0f680db01120ee41b94937875a5274aa74607a85602349674247848e181c8a4493188c2124a48ec5410a862b0a48cc3b329920a2c172922b0cba08d4a8e490f8c9e55fc39a48f19f9a1c6a183c8a5060d238637585012d69229645388a5103e262c3299151109e20848ac48a5903e264445284990eba01e449b84870466336a46fc6e70e3d229e8ac91bd2c81228e13a837e860f)))) (q (q (ReplayFast.packedGroup 6 0x3e24483a909ea003c1e4cc4f0932300c32b872f111a2074256841105eb10648a18c5882df1fb432996ff111d05b63f68653111e5bfc570400f891208a437585050a7605b49f78627001e1b4c32c914324161c749fb91fc801f01fc0b680db01c24fbca6a83a9285a08a437585052b46196c1dc82b1017a4a7c9ab8237006200b421d94fb26da058c007871112263f1ca1983c9286e144a007c6eb0e3a133c68f800e82db0ea411485070dd6141438687190c2a180c30689d712d242fc32d83b90166459c0dc816f02da0bd4368849f1ae6352414492ea85eb058c4eb942d05ae1b3c94f82b120d20a2401982f526ca0d641dd91b2a8672e1ca198b9487932cec5c38ad90792194c62854378a8224746288b3b170e194c1e4543586f602224ebc9d7138650ce32996dca85b2f3ca10d1372b0d506e398888721723fdc43954198dd61414394849d0ac641e40b995f9036a34cc8a1936f26ae0dac43a84f3061a5504380870905415036095930ea7ab18048e55359878230c62a19416983b30c460e935907822f329acd40d078212649ac8bb6983b30c4a0c8bcd183a4f54398866f210f34fc8435419a81a5064a0b8bd4986330c462a5419893250346189417184a20e48205417a1ba22644d54c31a81a12646189359a6b21cc2a06d40d0a86153c612540d98be150461853d598aa4f54626540b8cae52ba51dcc85146628ec32996faa80f300c6a68c58a6172c7c59d930b16894f562a48c1c89f713ec4e84513877a144a9dfc49d2bf140a63279028a7731bc43a853918dd6141c42c430d824e04ac1864e219c420aec15f8de0861b0c34a0f5357877241f2900c54126ad474609d80ef23330464a29879c9e1b159c375849d09e60f5c2b390b510ea184431a86470ba63c34a99516381de4ef2268c4d100aa0f64891d61d20b143d65088549143d0d3e378872702a64bdc1a7812c92cf259caea8763149d34de3318d36a17b0744891504f8ac642f2129d1f504a5163e2c793909b37157c6cd48f3868623ca7e3d2012331000e06780029e8b193ca9b49418a9e2502713c3ad29b9382e0eb91d0823704e408d494d8282382a49dc50122c51f462d1893a8c2327244a642338c2208ca135c26b0fa132ae2b28caa90b3117c42c4e1987723f1a26bc6d5209d0d363958e18814f127437594d1139614bc87a8531014e190439485050e261c243af92a31c4e269c1a68f4509ad4e9e1e183bf14194bee32796dca47b01349dc50ed8ace43b2911c6f12b4142ae13b821e9fbb4734a1d84f2934b11f47ae48fd91fa4bea2f2c5e513493c3683e82b09d4b036ca734e278e56488a48ec91d0a92150c55d4a75812629d26f2c3eb1f7136ce06580d31bc91d161e383c1153117561ef94b507c1094e8b7825305ce0c8a119c23313350e5e22f8db2861f19ecb728397061e06c439383970dce3a949d391770c720c3c0d781a30c7a19ec0cb80e10a664b649ea8dce861f3a949d391770c7e18bc1cb830f03660aca187c397061e4e9c7528f0d22ed0c3e3a28ea5274e45dc31c83970e4e1b9c0de862f238e19ec71384630e1a0c3c8b3831d0baa1232713c7451d4a4e9c8bb8639072e1c9c37381bd0c5e18fc33d8e272582459ca7d85090da600b4246807f046e0ac23a2c67b0e893f3e07382d49e1b06647084e0d88c61432007ce391fce3bbc7b28e011cf23f947ec940d01a6003a1cbc39701c219ec70685090919383633d94e69b9306846e74db381b612326cdc3d52d8a1d4c361923c872f3a949d39177072e18bc31f867b2dca0aca289c4990a250e5e1dc83969b33193c85547c79b32366a3a2c5a525b10e5e1cb867b2dc917262cb8488872f0e5c75293a7280e45dc31f862f0b910e5e3e394071d4a4e9c90b940b072e4efc38c918b0e891f1ea058ea5274e485ca038397277e1c640ee8745a58215d43a28eef1eca0fdc1648db3130a37b21cbcea5274e501c8bb863f0c5e0e5c2e4c1a105650e5ea058ea5274e485ca038163077607041cb87c70b9121460a0813b1c1917267b282c913ca27842e489e68f8f3a949d39217280e4efc8e382ab28164b0433d8509091a036c8bb863f0c5e0704158807f0fa2031c183850b0aea1b9cb5e885112e21d14ad18f0d1b921f1c20b940d1f9e11147ee540d889a11247e0540ba74e3a94a039177102318fc3178810a80f4fbc0dc8597258121468bb863f0c5e5af442882b0a7ef1c648e695a3067625c22eac5d52ead0e6e368839b28650c461888277253d4fa67839052a6631d249984ea58b163a929f3c15f0a194f6606580cf1b393a9633d92d89c9714a4a7644a7a352129a3e3ceb51bae4f6472587c71d494f9603f837ea7b33b0472583331d494f56388944d013a459c253837b004a336a9e7c3670f2a32f29e5d3cb1ed14f3635b86cd0d9635ba6ccc0d31b314f2e78b85d91eb94f2638e907701394f0e1b387f8a7630fcc7bf50458e9619226e7d0451b9d01ee06f807a861f0564a978423239a00bc4e0830f0225389e36a83150e39386e70d83f71c4d24568a9909a8c17182c0444907922a241c9d88f50a78317941af47dd8b5a1f748ee53a3827a4e8a9dfc1d924954eee28f853aa773012473653b587d63aa29d8c2c31e21456e36686cb22b54ebe0799600a74f1d6481b867b28194e8e19987c6a72b3abc76583f11d79) (q (ReplayFast.packedGroup 6 0xd3c38b87571a8e0edc2da84351a6a0fdc9f78cf48793003c32086cb0d9a1b1435b86eb0a0a06cc0d081b50a764efc26c94651add029e2448505001e190436586430d9a1b142d985b50d6e1bac1e480a702da4efc0bf84d90b6e06cc0d081b511520e9c1dd94651ade232cb2388ce915305fc1d484f51a3d16de87b84f380da122a1e4c3b70912003c27985b70eae0f240bf44f389125aac279483f81de45ea279c4f30a7a003c0bf85b5075213d42bc8841107e40347fb86a3a1f25c1c51645b7801e14ec6c8434f869e003a279c00f02fe1414375853b0d9616d42db843b09e604ac6c685490a860e565d78c7f16d10d3e35b9391001e122431c86310a0e1a8c38c89dd1a95029e2b193be801f0d3c053816d076e003a0b6c56128c1003e2828507001e05b405383a9053a134447c8079124a273445489c4869f05b41a788c7138d0d3e1ca816d069e0ed44df90e9138e27344dc8943134624824e3c5050a0e003c268834e93471b7c1e282d92c890d3e0b692c1069e29a21d9d58d21ba188c44c8740869f0e540b6834f02da4b041ca90e9171a313424c8c5f0dbe0f1431082d907650e564d1839502da003c2838505118e13424d1c9a30ace13541ca804102da271c59449cba21e507221ac9cb15f60f0463f8731110e3fdc81790cf220a312c61184351715271e4e68925138e016636d8058934705b41ca946107522ca44e689b92836268a594c395001e141c28284d095f7249426849cb939a13421cad2c102da2f541d48395183927261f68fb8937f19dc86c42a59fb24c24798416d876e05b41528757001e141c33b90ed2b7a141414e84d100f2249445688cb117a5b7c46242a5854a4b041d483b9210d0a96007816d053a0a942b386eb25820ea427a83b9137e1c24389929b139612744e4954102e6587482c8731111e221c448880f205e1dac5948afb15822b94b458ab496531f942bc49cb87522ca24dfc56707525af4afd8b2891a304ac1ed416d814e003c2838505075205b4468829d09a201e449288ad1152232a468c16d014e003c283850511a124be28989f691a30b4416988d482db1414283800f014e272c49783a905a20b4c268909f124a0104398816d110e23d44df8ff711a1272e2b189cb09a124be2828507001e029c1dc84d1124a242c49783bf0e65134616882d30111029e007850525b5003e1d4800f014e134433b875728c2217ca1495bd0a7a28ec52d44d189a2029c007834fa5820d3c626849914d2159c1ea90e915be4b8c5c68c5b07861b8c11f85af29120ece1d98b3e89a3003c26894610a7a1d5c33b95bd2852217c05383a90cb61a8c2f88a3b189235345fb44d1814e4b045ea800f07520e563988887205e29a456f87f528122e3459c8b3e869f1bac24e85612c061c241ca40a7876e029a186c3bf13e9029e1869119001e1bac24e856128c24efc31e95bd269e1c240539541069e068426884f2a233003c1d484f52232518429e9768a2330c341d48731110e4b0488c8a60a10f1cc4443902f145e421c4fa5119a172561c5265087a8122822186c30d210d3c360b98610861b127400785670e4e1bac282907902e64efc0da92e72e9e4dbc38487131e1a0c34aa05087801e4b048434afba8121fd457d50878ace51841d483b916512ce61eb940c96531cc444390b9205e2ce4ac38bb7158250245944b39979a2ce4a048ad699ab502488c95869837195c44448cd87820f1c4f2400f9836003c84392eb07521cc44438ff72bb6003c51c8657119a291c33784890752434c8df874114ce1b7c29e8603142e4efc66a82a0a5d7421c00783a9183628a451c865722e627ba843cc1b001e0ea427a83b71a3f1cc44438ff7205e347cb8391b71441347e2a48a231466195c8b989e899ab1c24b164c1b8912003c1d48731111e203c5208657149e516cb458411228629c2466c489001e233460d83a90e62221c7fb8a4519aa5c3c8704c1b8912003c46683a91836126427a8731111a28e440e84ad082210648a18a649837506c2a190dd113226ac60cc3c713d1275e208914292ab19a462543c987522554522866f19aa0f2451349558752150c0b68c85144123361d48a6309ea1264398888d103a12b4208914314e25bf45204839878a43548678ad48b0318344b8400f876e003a0b6d4970782150c4d58839113214443b488cc801f1224a0c848909ea003c0b6858118320ea424c8731111a2074256841122862f9c20c8c208b030ea427a85810e62223440e8baf292e12b4208914317ca106460d494babde2a7a2c0c54321ba321444c8745135505b600783a90cde05b4a0d8bc707825b2c39886a9110e40bcb348ad082db003c1d484f502d90f2639883c1210d05b62a49768801f12241d484f5079205b424483a9001e450c2088c1f17d64c04398400f89ea003c29d87170752568c2c08bfd18a21cc420c88911eae3ddc3b5972c8b0312641d48731111e22344438891101e2074817876b095e160408381f71226252c1dc94e32615252e32b96d12ada058c4aa491397565bf45ee416d89120ea427a891317ae313c24c8731111a20742568411228631642d6816c922713d490083a9285a1cc4443902f077253f2289c3bf2cd1003e007848904521bac29d8c1f17d6144c369860d22865b4438e93ef0c4e252c0b1936c8a27307c5f596fd1855) (ReplayFast.packedGroup 6 0x4c2603c829d285121165e0884510e12436370890c93970f344e59668a15f0f448574e5d897a131c72e4e5f979e4c245c34df19be2397c7b68f4921ee3c829abd7190a9a153c55c47e9878e1fa266fccdf16892e6637086e517314d3e1e383c5151d2e463728b909fe71fb460244cd8852223c266888c830f061c6c38ff2a68f0f145a6528985020f3494450398daa40e2844d173151d40e65bf871ea00f054497c49d9878e27624b9c4972071238ea4b83c111c6401c8448972a0730b6c81c532b9a9a30aa993c3bf28153e5ea5d8877847e21da7c9c6d30e35396e7cb8f930982396a985d02f077e5694b185175846a45d2984c7f515b1425e2d6816e899b215c41284cc925b24b441a4e6d898212f4736497392e654e2266c4cd212d442e372823f0786442c84b52eb86ce5cea973c4112039403e1e6900ea5af1b0c38f50af830e4dd4857529b9f3e398c2608fa4925b1944496484f909e5422948c7331681486e16e8af4a4271ba4369932a987b1b7461e51ff818217528cfc1f1065607b288cc14116d13cee6408f8c9d7f3cec75f41818d961afc0c0500fabae403c1c851118b323e9210dc21b20c506063668181121143de06693a29e270afc1618f12a1df1b0c38e50ed8b323f927b7c6b90d821c7279dcf3b1ede0fdc7a550d9a8c24b2270bc94d25a2385a855c25b04ca3c5a849d3d90192375a843d3a713ca0ef44f1500d9b2a14d2725cfcd2631040e0818e4aa01717ec7e693e509253efe1d683b113f53e86a918f5107d23aba74cc45929fd3a0674085771d313e6e072904a9efb180c9d24f778dda34d27b0c6ed0e3e1aec1af40c5818a00aca234f3b87ea0fcc79d4ec38c9e486a75bc70f0e061b424dcc9b91d864ed475b4efd8dfe1c2c0a894269deb515c7a783e91ea93baeaa980f726f13b96350875e9d4f29d49b492709d1308bc8354e7f897a111c27e4e578e461c7c369932c9c8f118496b4e418846108404393fc9bd7096412f8ef49b77113c2248fd0829704fc0a54daf805a044a0a5c14b1c81369e0a3813b1cad36367f08e7909863f626bed1cb046d31266248fb69adf1c1c37d86d09aaf2de439d4d4785da1bb44e04d358daa4c9a68fd0ab242531267d985771db130ce09e8e46983b2de439f494388b2114c207492186464c8436791510a6907ee0fd9111183a24840fd89431aad24860fd911103f630744908d56983b43dc0fd4bf79c923b942618ee6926305cc29a439baeae24c217aca2b083228820fdc4890736404c0fd422d845a01e20fdc1fb05ea2ef45eb8ba31762190687290b285eb19041cd8173037a02cc0dd81fb075a3e6c7658e8917ee397c60e8c3f1806130c7ca91b905ea3e3a60ecc7f1f464fe406986a11e9119060fd8a2903f619041ef95c91f0d2fde9d7814d210625a4ac8464183f619025bfc37d28692dd67cd8ecb0aee3e82597c6b90d821c6a594c9690e35271e042967e8bab0f6c0f541fb8736404c32d839b0e5207ec7cd8ecb0aee3e847d186a10d163d241fb83ef1eda3e1c38586ff07be078444a852723f60cec8a885fb273d07ee1cd850f165207ec4e389cd03c2079c0f481bd273e114c7778fe11d2e39e47008fd903f22dd20fdcb2907361ca40fd886302e606f40dd85330c7a175457dd0832b9527161fa939483f72ca41cd8b2f0a5606f40dd85270a5611b423787290a1e4f140fd8ee71cfe37544e281e707b63924196813f01de29d49488116938b548c0f58eaf0d3a27120fdc67b03f207ec1f483f315f6079c1ed86ed211e270436884050e161c1c1538efd1bd63df47bb803b008e2da257dd52315f63b625bac4c32ce92da6131919e967305cc2994b2f8736196c597868b11292cbe594817307352ca659483df138d2ca61ef952315f61a847574afb87d21a847a849dd851200ca4e6ceef1fc215dc7f249c79dde0fa47dc49c5a1061b544e242a7aaf21bb4ac882a6938b4ebc4dfd299129126e64dc83e707ca3a9a4dcceb907e23aaa2eac65b23ae08ac0509231299a07c21cdc39b0ebe3bbc3af85d4931349448c845d59f460fd49578f6487370e6c2b6c5690b323e821cdc65b0ada0a2c39585990ad23bac7f283e907ea0fcc7db8f611ef61a3438586ff20c226242ea8d49081a0e6a4c4c5690b323bac1fa8f6105a60b441f98f7b0516424c0b890ef037617ec8364955a99207848ec491b8dda3c922b6c56d1236248649083b112aa1d7c4c48bbb179e2c142a386dd291e2f24329922107d20f941e28ebd06ea2d3a4c4c92112aa1d7c4c48bc5238636ea4c4c3b12bbe2c0ca478bbf23ba221c7fb89ab078e2a724aaceef1fc215dc2b48fe492430eb448dcf9b1d9615dc2b48fa08adb24844a189891d963e8c3af856d187e313c24d891b171e56442f8860d280d15b663f856d18662dfc36e95912d96180c4aa456d878231fc7d1856d0a9a2dd434d9590931324844a18ecb13122d043988887205e579a4c4c3c118fe15b4597873323fd15b67c38fa1201615b40f381e91cbe571c6f84943875a24865de8bd7119f577c5e348a987b63ee2320c3ad1451189e06d86268b6f1a2c34b8648886b4ccc9b180fb268d0f26224844d1f7d0d3e1a78eaf01a2369a1a7c0d3019e36ba053c019089a11146be400f814e003c00c85b3069e271420c8988869f003c1e490f7014e122428285070752))) (q (ReplayFast.packedGroup 6 0x4f9c25a8cbf2cde336201fc24f024a4a0400d80150e2e09e438c815f1aaa037c84f8c7d014e117c67b80751a1e33e401f839b25b619ec138439b8aea0e6a127c125002a006c38b8719250218c4366888b003210442d98d5b1a222c22092c015024a006c38b9546824b006c0928cf88037006c12787d100290e6e01f8019007a105c0a0813b194909c600c803d1a1a32e488c8d8e8037006c00a824f0e2e4e82127c01b1b21003e280800e8037005435f86b7049e165c007801b18ea039c38e86a125a9006e00a8597001e09c4389801b25a6006420886bf0d961b142d986b707724c92138c24f1a95006e31881b50035093e00a859708be003c9f3401b8c860ac200ac01b002a333c2da85b302ff274c1cd41058f064f4a00ac015278e04140cc848c820b041412781bd020a00549e38157062a420c0898d0701d232a463e817f0e2a30cc661803f1b0634346c78cd31af20ca43d09402849f00540bf8643035e03849e38631013e0aba0bfcd91020b00540d981b11a51025e00c84110d7e1b2c36285b30d6e09d41899324802b025c127817f181a00540d0810482ff1afc35b871b18ea00540d0812584e234ea00ac097003600540db812501c2006c2dc89b302fe190c36683a5003210449d593e107b622122dcc6b70d7e006cb1a871a84e30fd46ad401580360054092cc751ef21a842444015836a358400d8125002a06d435f86cb0d9a1adc29d8909136609c200ac01519c6034463742718ebe19ec0bf8715003200f42da85b904e232cc1ba831327060f6c4ec8d051ac6346c0258b6884e309c4279c07309e532de2b583d50ad13036073809e93671d5c24442718c861b341d3874704e20d0c0f383e084e31afc3628d07279a07a42b841058c8618c40cf82b28133079c6fc401b8d9a006c0828ccf19f6020c13b80992a6206641914099820a333c67d827718ea006c321863104e202641584271820a333c67d86b70d7e1c7c2ce827104aa15d401f8d07198e32a46198c0c820b006c0828199278e12360cb8d54820b26cc3ae848d020930366b08cf4820b041460681c1077232ce3218631273a0ac2606c9b30e2a16446b0801b0aea006401e84110d7e1b2c36285b30b6a16e435b8099007e341c6548c7d014e04dc6068275264a4f8417b93831a2e1dc44158793196e042c6684c0d803606749d549b38c861afc35b871b18ea18c44d9810503824efc15849b38d7e1adc38d827d224e16cc2da9197090e01d46838c750c62349400d81050c86067415793b716fe25f6606808a910b27648a5410580361afc35b819f0b3a068438d8c7526e5022e00c85b3130610644d9401b8c8618c4045801b199e33ec63a82772e624eaa00dc1050eba006c246c0e7258d006e045801b278e4f7a00dc1050e2a16742c8808b278e15d40d788850036341c65480a7091a34740878d64820b022c0ab86bf0b6616d435b871b224e09f48cb84871fe2349403a8105091a16140de8785862a58fa246c04f195a04dc17ac1ed1181041635f86b70e3631d49e386430c6206bc157408b8d6e1afc045871f0b3a025a045c6390c86022c1ba81050372464c2c2859d22ee32ca082c08b020a0ee40dd41058c86464c31c86cd0b0a06d42ce917719fa414a045cd610d9600642ba803d0d7e1b342d986310b6a16e435b939d05ea06e42c2859d0e36449c63a827d232e121c692944b00ea31f401f8105026e1234027897d2706022c3c28d88891b35b48cf88c085eb4f043ae93d7004e4a849e0859d037616443ac875d01c2123404383b7233e0bd29ebc0e1091a01cc0588d64a7834e7435f86430c621adc38d8c75012e06d41574c3398660062694d3c71aa934769e390830c8618c468e8d29055d3476661803f1a2e34728f2c3e123c933f69f08cb28117006467e808a9a3b331c67a4cc39a3a330a67ac019007a105c67a53bf87724eda659c17f07b6276465942f587be0bd46594d61a7ae4f6a17ac17f003216cc1e082f4996700646598d60a4d709dca94516d84ee0c8a679c5a90e3649ac38f4cc399e604fc6614cc7809601246634cfd84be096467e45d5a78a1752855c44f22d941760f394e08d2b1d1455b83bf17551a263448694a08b13949d74f1d8e52417275dd0ab1e390e76395839d208908de70882ad23f6428411b4de3942e0f0c4f74da788a64e7a1ccc68d073135de35d8ca3063530ce222844b1aed052e0a58da718663aea4a2c6eb09d61acc2768055235e25126edcddb1bc54c7ea6a96209c6b09746904d7b807200f471a4183a63e071c0c1937b073e1b0c6bd531f89d6015498f4d5990ce356439153b5979a153c5db4e219c423d5478b82c31bd14e9e375944f09dd43de73c8f311efe3d9487b8e009f83111c2258fc0a63f4c7c703c4ed0d661b3c6bf4ddb8576376a4a6c94d1c0d3b86227844d1dc13d469e089489af713ac02a8d7a8d671acc35c84ec98d338dc6348fde9e4f3d446fa8f731cca43dc79353a5997212ac6c152d18bf63926865848c9c2f3b9c07a8e489c0f4b4470b813f1c0d4e8e0758c44829705240a5476184ce1d829c8c5070a0a0222305c60120391826304860aa6ff04acae54ddb857e376a4ecc3c113b14dd62298490a6db0f543f04e619f3a130c7304de3a6fe378a9b4d0b92975432e03f90caa6cb114ca3644b7896e564a888c5692221) (q (ReplayFast.packedGroup 6 0x19442d466181e205c43308ab716ca0f0c1648667215a17c439183650d9a529c7aa94cd163d19866a180f1299619826a6cac32d5a2b3a6a1cd23152d1986691810988d212643278575150e0ec4955836705b2257c4478823101e0424ba296990efe3ba2182cd23153d03c607883050a722982182c30501e303c43ac80f10cc2156c37891c72cf6350c69d46618cc228fc52b96ad149934961d683b11619198669292190cc2350e2ad91c7196234241a188df0e46219c369975720dd198632792330cc244e43978887217228d4a5d8a328cc348cc3278fbf219a3214447853d127a203c41e91770cc218bc33e94631a4617c42f98411203a27c2692cd430c9e1b9c69296870a7a3534b758a329a9b1b9c69a96869a4b193c6928a351466352e2a596ea9a4b3494373864f23a65b44643913f02c614f44479177101e20f4317863f28c6348c33e9193083227c42f889709a87156c37891c72cf634ee7798453288a405cae74d358a7a321a692d5bf190d2fb65f697171869213e4878ac481e303c429c8a6101e20c1629c8a371a4627b2109c2d9109e0c12078c59d1a490256331881d103e195c23484990b5e1b6ca1e88792d96025410980f102d25a543d58413105212b42589691028a13f213fcff70b5e1b6c867943d10f20eec13f95569a4b349469a8d3b147e288448789e69a7711a432b8d3b145e0eb427d89f49a7734ec89f888f101e518c20c883d0cae430c331867d0be21bb438d86d3149134ee32b95df227e223c443880f107a3fdca3184191a76287463f8a2e9a6b34945188a77121e27da692cd351a4a350c51f94491465350e175949f2da1349669a8d43147e283c1e28d249a8734d464386570a9a11a4b68913f02c6223c4439229101e20f47fb8473083234ec50e89a3141134eeb2f85f129ca284c50c86d3228934d65208657227e223c41e8a772afa27da694c6eb1ae63282692d633141d34766578db09a3746848cb4d179cb639747304d11928229120b0c35f02c2479a00ac0151e390e7600a839c9a1f00549764689802a1a221ccc0150731343600a90069a0f005475b4d05802a5092680c0151df933f600a8f1499f700547bb4cf9802a35ba14bc015052d16de00a85b699ef005469a4cf5802a4de2679c0151dd510d600a843499c70054a134cd9802a4f22669c01525f10a6600a829891e700544794cd1802a461222ec01508b9333e00a916691f7005447d4975802a25d249fc015127d263600a898c852700541494cc7802a4a62661c0151a851dee00a877a934f00544d34cbf802a550265dc0152d45029600a80a4814300540504ca1802a328204dc015013532e600a92a28633005418c433b802a0cea04ec015013932ce00a944c995b00548af4ca9802a4e3a652c01525ed31f600a923a98eb00549a24c6f802a4bfa619c01526091c0600a8700981b00549334b99802a41da267c015099d2da600a90608c93005432446d1802a1b4252ac6eb2071274e3e996ec885f100421749cb8d863c92015c02b006211b443e49bfaa9a52ea4bec0150e4e4cc24a7cc7f2e012426171835e8cd319bc3348abe8d8b2f8c3628aa691c72e844878aae910b2ebc4878aba8fa32eac8618b9c8e273ed47d684ab1c611b36a6489888d970f0451346c596aa2f7c5d446bf8c7a11bc7a185ea8d6f00544df464399e22eb231cc9d902c918c635d92d688af115c89046079a9a2f722dac5b5148116e636e8a548b6b353453845b3802a1c3c4ba44fb8ce24a22249c671139512361d688e28737403487342718d9e448a045c33d011509b60559092849f03243034181875a582200dc505003505fe36e8b98826f169498d4125867a253a06fd0e521e211a435395ed0a21029e13790c6813f052442540978c6a5ca2045c26d234900fe01d8b6880371acc8d7401981ce117c71e4015803201b4039801b002a1694245401b8036022c00c401b8c8600540d681ab003600fc00c86311a021a84159403f803200fc045ccad00aa01444be401b802a0064656805500a2164c00d403f8d7e1adc38d80150c8618c40d681ab18ea0aca00dc1370115006600c80970fa2005401f86310c863cf400c80970e2600fc00d80150b4a1b3483586430c62029c1574097807e006c00a801902ba039422f80890c621afc32186b710b21c7413b82ae8037005400c815d01ca117c044803f0c62190c06f40198b6616d404b801902fe333a00cc125002a039404f801b007e00649d593c72749049600a86bf0d6e1c6c92f871e812f006c00a86bf0d6e164c679401b802a00fc3668097002a039401f86430c62056c00d845f0112037e31d8275055d006e00a859f003218e435b8f9b032a069c0d590bd0036512cb5381810b3236142558cba814f006420886bf0d961b142d986b7264a4dcc0589397034606446b2915b024e4b4a04bc1a7035641ac9ee403f802a00fc0ae800f0b4a50e200dc6bf0d8a006a01fc0150d7e1adc01f87211ef2025c2d481a909121a849ef403f802a039435f86b708c2497c38f89d30b52124a00dc1d3039e4f3200ac01500361f44092401b8036049435f86b718ea1c7200dc125002a1afc35b871702be1c6413c801b278e039c67b8859213e006420885b30b6a344427d401b80360494366803f20a60a7c0e08125007e0bdc00a871704f2039c22f80750b2e) (ReplayFast.packedGroup 6 0x48bc41b88910d9a0ec46428ff28d9b337c58f46c58a7a26b48ea46a38a7a1a8cacc8c85163e2eac55b8c0505b61a54b2146a38d8a1cc44438ff7205e1a8a362c53d190e44e2351c53d0d451a0691986ed1e4a14f429c86c50d020bac32d83b7232a222c0cd82211c821b341d895d28d9b2c546938b368d031a0453146c5a4661bb4792853d0a7243a43408bfd16762f3c9938ad88d031a041d6970b0e611a0654f8b05145a2f241e383b110991986906934d20d518b632d8b688c37019407886078b0a51822fcc2d90762186a2daca3b076227f22a9cd3528c110563f5915487170eec88d42b587622c52109c3c1268d05be3038baa81e3084c078816f25be09fe54b83bd155105be03282b501e20f6c109838b0eba161424384852bb2154c0b783a92b32295481c8b7f04fd05be20a8bab17d62adc602847b02dd105632b90cd111e203ca31841917ba2b9c615847b2dfd05fe7e395990c3632140bf8bf4842703c403282b507b60e2c3ae8585090e1214aec821320722dfc1dc8a5504fd084e3ae83db090e57644ec82132b6e420c38942138eba3c9430682330dd21c8c243837f04260544aec438b81e214e41c5853901e2019415a875d0b0a121c24283db082a57642a985b50bbf195c3298bf88b6b31fc1d690888aa7183411980750e45084e29e855d04250e2ea78838a81e301943ae82b50a7205c4078911b0cb60edca66919507761aec16b86c30c6231cc38d8f2506ca44d42f8928306564f140f6855d0aa62de45f684970c41154e5c38c1f15b2314c8858c3a81e3019415a81710eba08a488d865b05160edca66919507761aec361863118e61c6c79291350be24a0c18d832b278a0abc0f686890a7a1194ac684990aa603c21f1d61703dd0ad6032875d0a720ad41f18d03071610542c284850bbe31fc5ae8b830cae22ca20acba1169e2f7c54f438b97fa2e1c5e7838b15b10f8e15a80650eba14e42c283e3082a153c5088c7f14450f8e3ae83e3090a177c68184871f76510c47086eb136a295469d81510e4617c47df85b48bbf08a4639860300820dac391826f210223ec01886b30871154e44b89a9106a3184573964d172903c60788ab6856b0ad403244fb84521bacae78d3b02a21c8c43386331a1d0ad63ae83e12bca272c15a441587c2321c95d8fba860b0f1450a42b58cb60a2c1db95e524ca18c418d819f0569084e5bc91d481e32d946048213163d01960788065012a1d64b6140958a7202542af87590dce23248bb92170cbe0eec1828bfb179a2b5c5c2838b8cae0eb41408c7a860b193c44288e32de244fc691888f15a620f436988f0812b02542af87590dce23248e39177242e4814b72863f0cbe0eec1c58ba916c62ad46038499075a0b7414086e320760c121c5c657093210541d690cd008a11ec447888d2d1e0a041c58a9524122ba220acb55154e28b41098b0d07721b546e7931d1a361c6a04ac55f1192025424c864f0eb2471cb20888f111a20f4abe8a9915165b8c55940958abe105425a864f0abe15d43ac91c7242e474c68488a503c60d44691913f111e203c41e97450d0219f4476826d1bfe02546eb44158c9e1054b20888f09f620f4abe8a992d1a2a2a20ac64f0eb21b9c8e391d3227e223c41e867d0be21c6c39186d525a10c162d7862c85c308ac191409582921d82032c0f10a72019404a8c5517f6195c1708bcd075a45cc56b42e18a722fec08490e9170904265ef8ad6812b019429c80f10c9e025408482e1082a157409584eb2876238c18285530db623dc56a93d5110a5bc45694415882a154c36e884e8aa7198cb654415ac82221c7fb8bbb0dba252a170cbcf121e2b62084c109012b019404a42dfa9ca2d3a04ac539012a0b7c6388b5c85bf4d3cb198d23151d02565fe913f111e20f45528ad880cb03c403282df012a0b8420a8ba9075a506c5f444158aa6157409584eb2da2058c20a45538cae577c5e183ad22e62b32170cbe31816195c0b283ad0e5e221c8178aed281248cc5a4409585be0b8404a94490c9e154c47b8aaa8aa7193c3e844fb955a243c5cf4095812a0b8220ac34503d90b8616f82e10cc1104e4878ab685c301940788d352da2058c170812b03da0d1427542e19a46353216fc065021343a407840658b3a019408482df05c22d8c54a8b5508d2195c1d684fa85c331fc36242df97c6302c5cd83ad0932195c1de82dd0e5e40f444786e3101e3194a31841108324f54631410980ca03c4084817105be2d8caef89a317e60a1c58e42df89320e0432b881f0fd244fcb6890c3111e221c407974528c6023c2098b6f0dbe2f7c31082df12060b84b4a41099816195c234849917362bb41e194cb16920ec41b382d90426208c3978c65111e2234407881d0fb65a6493f84ad044210642a94095ac82223c41e8857101e221c44695df0cc6193c2ba96d12e8a518cb2f8681082a10641338ce70f0220042fc85df01290196327857500ca0f6c08489d90cc63ed476f81492bbe229cb199641111e20f4340965f01a61d8416488dc82130424330cab7121e2eaa084c10916ae243c54b410987b6348c5548109077a0eb41dc8f8c84ff1b0c9d7906a80cb193c07881710cc25904447883d00ca31c4abe8a8a80cb5904447883d101e221c44686630932193c234895f04fe1a04ba294632cbe105420c82670bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47410384358aa61054a30853d08691056a3086e70eba162c7924207948204741d880f10c0e321208ec11d0dce5be4b998207082a2c145918b15075a195c866888726162a0220ac3bb07621054866888f101e289c32b94af11ea2aec85b968b13e110564c38ba1155e42dc2ef94ae840f4524373973307765be407882070ba6294424b8a030bbe0ec4397888d14ba2e4450a4207840e170c61b8b2d158a2dcc32b83b10dc608fc20a872e840f280c24b83b1142a081c44690cd0fda261c85b8bf8840f0b64a9a8a5e823b03c43ae822918765a0c5fe8b3b0cae0ec4397888f111a221c6c5881d205e53a45e7811d18a64844a9a8b8705ae1984628841918d6495208ecbfd0cae1cbc446881d13862cec33a86e900820dac2e6845120fa314420c8b9122fe12c45c384f5020e196c1db82eb111638aa078c11d040e13ec2ae85550a7a10ec28086eb0eba03c48a286b9192e1c8cb358485090e1614643896b060a0f847dc42078a021bac3ae80f1228a1ae464b85ab040e240a27dc485090e15742aa853d08761404375875d01e2451435c8c970e461b5435d88e12cd625ac27d8c1f18a22cecb45880f111e0ec486644fb990a0ea48f2959888771404375875d01e2451435c8c970daa1c8c470811d08760a84242848712d6186c4818e9d0a7a157421a443b8a021bac3ae80f1228a1ae464b872304f210ec0a88ff088771d7407891450d72140437584ed0aba14f493b86d511c210d62da8a36823b1404375875d01e2451435c8c970e460474280875d01e21c8c0ad94d5090a121c2c98d5f098a0dac4b5820309f50476242863a81e3185446586130c0659ac3ae811d090e140497e80f1011225ac0918503274e3d840d993372736373a08ec6151196184c97e89a9110659ac37585010eba08a44e78487011240e421a843b0b66420c08e81230c625794b09443b8d0e1a4c34f86150c260224375822908760a2c5b4961b0e4a2b4a21dc69f0c261bac81c86150c0614ac146828923b641a46b984ef087600bcb09906d1f7e37c2295c6930d3e180c1148d0f055e18cc80a852b24fa4e9a21ac6870d261a7c30986eb20721854044860304520edc21a8d0f0c662ad43928ab315a7026c2384ab58d3e08a42d9812307ba23f221ac28d0512476c14d90691ae60f7c55a9083086a06e255ac4ef08764d8c0dc906d06b23c9a559c6eb274e1c946778d490371273e3ae85010c26185430185ab1ed626d2441c55d110526a6309860312763fe4b9248839196185430188831fe1232e2f888e10a0213144e7853d0aba22e446289a911952ab60ad9190954b003cb2b4a5580c207f251ad1210a6125ce04980eb0f621ecc3c3879b0f4e1e4c9f5886502d2042c372897293bb0e0c89949d981de0cd408b49cb8ab6240a4c1cde10666372a4a5cca520f52506280830e9207186c2d5452bac2614ac0dd48f1937a338a2e7cb9924fa173a262c0511e3112e626284b91ce512ee7e984bb1cdd238e8868fdc91bb46547fe8ffe91b345c492392330c264c1a468c159126e419a464c6eb197d22ce0d98326914b40bc7fb83ad0a9e5c1a44bc2d70da21cac8f6921b160d22161d6973e90d711acac647f38ace15744358b410a7a158c6278c2715c250243f98837049521ae2ae85670ac6309c6278ae1075a243c84b8c5f291e3162328c6512a6d1fe60f888d103d91b1624e915121691986376875d228627044358f24872f0e5cb3d86c4826b04d407e866087fb28d41fe888529962e7a1fec3fd17ea170e3fc8aac87fb170c5898a35076e0ec488d90e3155a0eec5ad96af0ce243545f991251136196c16387db07fa530a3fcc7f9114a225c58948a597e6199c16483b11b31225e2e18479146922161c085c3973e2ab41d685c317de194c8b98bf5146a5b84442875717e51fe63ab88851469170e44b8b9f075a2ab44c186ed0da622cc3fc82c917e6482c85b8b1317ea170c36d8c9b17e11fe645983ad077e22941b283750ff22c4a459c3ad0be218345f9938d10da229e3b4973e914b1b4c1408949114a2fd48b9864f24162fcc45380431625229e33887f1221e421445090cf058a31dc5f848a5930642dc1878bf2912f2e7c1d68aad0502260c5ad90910fe2443c41e88a1112e2fbc86a8bf5216e2a945f9489796b6225c556488593062ab444287e12b7642dc1ea8b5b17de225ea608b9e910b12242af820310b61d64a3083d717e60c3c04a904690b71d642af921690af0b8c919917111b23832427c22b1a5121361d691370a210d5e1ab904485c30b9c170435986b209fe96f827e9047445c0f391c68567134432d828b076e5314159827726b91fa63f48a7684ff276413f481f851a2772400d4e1036d1fae2a68a008fd3295c2a68a6082c305842cb806482c3058430187e9040f1d742cb82068fd3165c30d47d1a4de24dc91847138dda1b54671930e8d9b47344e046c599a607b2351cfbb0d031a04a2141618b2e0582340cd110c0f510c4a0854d14850586303875d0c36121c242896b0e4625a43ae86810e461a7c3188485090e1bb429c86a31de2373c0d98161023e048ca2146a38eba1c8c34f8631090a121c37685390d463bc46e781b302c2047c0918d108d473bc42a6854f1b9e06cc0b0811f0246290a340d2330dda3c9429e86810d460bac362865b076e465444581630442) (ReplayFast.packedGroup 6 0x3ad465a8e2502821e2c3ca955b05ee0044470835306563cfca008efb20fa25fc82441c5888e027a05dc33300ed004602f8eb5012632d40088f1701763bec3c587c504ae084412186e3038a090479f824587e6220c7a7424180be3ad40498cb500223c5c05d8efb0f161f1412b821104861b8c0e2832d0f7a074417b926883a3055c470837e838b1e243d4878b0f2a017c75a8d391c4a0504076955b280205a40b5849907561b241de94408177017c75a8cb50f121ea43c587950126088405d8e25028203b4aad816907560b6c1b383bd07f21f6418140bb80be3ad405d8317063a368205dc32d210639541998f3f02ae228a008cf1700be3ad465a878b0f8a1e7c6628efb00ee39540e880bb002203b41208e25038a3aea0e8c05f1d6a32d43c5879f00ee39543e28cc51df605040a38e251e7e071618b90828177017c75a8cb50f121ea4049878b0f8a3c5c6628efb02d605a43cf80771caa25b43ca8163016a02ec1dd81f10a7a23f41f68ef507d20e1c18990831c4a556c24c8f65060606d43eb8db12172445449c40bb80be3ad465a878b0f3e01dc72a878912da032c7aa80bb1e7e0fcc7a7805f1d6a32d43c4896d1eca06d444540bb83ce3d9c02f8eb511c201841a18a910aee3d7c22f807527a203846d84077827649ca02fc05d1caa01dc7b381c903a607547428de91eaa024c0e88f17066a017c3c587890f3e1ea48a78e2513ba06947a7405f80ba395403b8f6703a6072474281d51eaa07140e88f1700be3d7c0ae8de90586024c470806127d6322405d80c71b62427c7ae845f092210a4a07836b11fd017e19a8de9058612d409f84c313b23d743d187a10f921e349f5805f048a175c43d41d183a23d7c02988e108be42fa0e8c1c5096a017472a84c31eba04fc03b8f6703923a140ea8f5503a637a4470806108a603bc0ea81c903a242041969741022e083e3ce87a90ad2143c53a41d180620a3c21e9117049209fa0e2c05d1caa01dc7b381c91d0a03bc0e28f5f11ce1e8440281d31bd2024c02488e103a2110c230845908a63d647ae803d080210bc3b285d72796083c12641d181ca235a0e2c0771ece07547aa81d31bd2238403084f502ba117c072808926263c5c16188f911de158c47a920111d501de47080771ebe05742d980771ebe017472a88e1038a131c7ae805508aa42fa0e2c0771ebe117c47090bf00ba395402a8f5d08fa07143d088650ba638920e2c78d100a50ac4a989cf1b6101de03b8e85031e07fc0e2407780ba395426080ef11ce1e744b687a9151236c403b81d1156b30bc6f441c5838e3d540e28de900ba395426084f50a7a2384072860701124c4c2628f17058623ba559ce8503363d9203bcf5500ba395404789dd00ed2a260d58f64939f261c7ac49a9801e373a4c3c0612481245e7b48061089a49047ac48e180fe021c46bc06109151df66d8808f1df63d3c9e987810efa1ef43d392cb24d1232e0a4844f0aee105a445d3d31b61220e0d98f6491030524b2c460788be1164b4f43838dd61c7c7fd886680bb053c030805d039a4c6203bc8811e9d01760308a891bd2174c712814f00a23d5403b86070386073c7428f6701da024c10088811e9e0e0c0b487ab0f5a1e543c68cc91e7e017423e8f5d24be4dd486f94d5074609fa02ec09324e202ec02e82c32ab63c5c17b942e8eff053c98c4077865a3d542e98e2500c2181c0e181cf02563a147b388d701da024c4408f4f07060f943bf81691e7e017c3d587ad068e1f143c68f1700ee0b0c86d95dd0a8a2a72440c1ad1ec91dfe1c183e502d23cfc3d683470f1a504478b4607829e177e03093188ba7069c7b244ff89a60272030cf6500c2167c75a40bf84d23482030c5750bbe154c0308e85033e36c406781fd0f6625b42e985df00c2462c74240618bbe154c2ba877f1b6202cc0588061017e37a2030c5df0aa615d43bf8db10362389405980ed036a3d3c0fb80611caa01440658093271607f417e83010f623cfc77d87a702a209d40b4808907063d546fc834309fe186a2efc0611caa15d42ef81d71d0a181c7128141110206d43bf8db09103018472a85df03c63bd2303c0611caa177c0f181b31de9177e0fb80611caa014430385df036616142cb81f10c360d0c6e745df9bd2181c74280cb03ee15d4712814103fa1ec43c3927100c2395402885850b2e3d9c30d969f08fa04ac2ef460780c239540d081d91de901863038f650b2e3d7c2c28f6709823ad409d85750e4a3894075921f0f361ec40fe806101e91c960cd81b11a3a3a12330c19f1d09181e2cf8f648bbf46e47ae45d3a87e37a22e1d43b1eb916d606585b3a25237a22a9cd3d0292051c09d81411ebe3cfc72a8e250a57483407994e106960cfc35a84d30da1140e0cf8f648877370c6d485771b7d10d617981752329081e74a85911d2d05fe36f965c823b081c0bf811d086a282a103c17f023a126407896bb163e2ccc32b96cf165505fe08e82070876450c0bf820580e64a920bfc11d040e10ec27d86ed0d86450ca1d80410c1a5aec078875d0466121c66d87230bf60814481853d2bca05fa27dc65922861b4c3ae8f250b0254bc48b8025110110eeb5d80f108760ff460283b10fda221c9b48bea88775aec078865707624334447888d101e10ec621920f185510ee40e846909321064b7796f6840f)) (q (ReplayFast.packedGroup 6 0x6c47b2404780be3ad40838047019e36c44c3969f00be3ad447081530b69011e02380111bd2017c75a814103ca3d9c0f188e103fa23f42bb815122523d7a023c05f1d6a050408380111bd207947b387b51052011c7af969f0aee39fc2e14047802237a44708153225100460088e851176017c75a80111d0a02ec0ec8e55008e032c0308f650336067c7128db1011a117c19793e7096a487c07cd2cd0f3902ee02f8eb500223a1445d8ef4816b2194712404780223a1402f8eb51eca011c7b381e103423bd2023c05f1d6a3d7c0a485772c161ecc4b680111d0a3d94065819f287e36c2008c0bb0daa093c72a80ef00be3ad409d8163048608f400880930196011c4708061016a1eac3d6879f0f1a458c03b80b9096a0cb407c8f3f02ae0c5c18a8efb007608ec78b948b04a204941ed91ad0a1903e619684b500be23841b283331b9e3c5c18e90811df600c41b08443084e084205ac0bb05ee058c05a805f049e07b429e8e5501de3ad409d8243077608f404980cb008e29d40b4850f070203e40fe81d127c649c480d84b50dca126c3c5832d05ba1ef41ed8749041e3cfc6e783f306d20c741228efa841f1b5469e8b9905ee238418b830b1df60cd436841d180be3ad41278e550276032c07c81fd002203bc049816905020e0453a850f01761b5417b8163016a07b412183bb047a34f433981d11e7e0c5c18583151df63d3c1c2820f065a0f6c3a4856717321b441ab91630dca1f8c689877d122e13e438c8f5e86af23843d187c1066b49a478b84a704a1083e18b8efb06161b5417b8e5502c6017c75a88e100ee1e8c3ce87c112da49a49e88f171b620d042ea908104a2159c01684a720ad0746008867301760bdc1278e5501de017c12183bb047a3ad41b283f31b9e0c7494a858d05020ccc48a909081f300441278e5501de024c0b482810176017c75a813b04860eec11e80cb008e1ec43db87870f3602e48b180770ce60b7419a86e50ce63cfc3f18317047600ec77d40bb80220744339806100be3ad4121824f1caa058c05a81ed01f2083c077813b077608f404980cb11c2469c79f80bb14ea05a414083350f361ec40fe83870f9e0b14199825b19aa163205dc05f1d6a04ec47087ab0f5a1ea43cf87b322c602ec0fe8f17210245bc0168efb29f60d8427c8f5e866b01dc16e80bb07e6426c8a9966883a3018402f8eb50486093c72a8163016a07b407c820f0a7a03bc09d83bb047a004404980cb008e4f8c938901b1d4e126c3c587890f0e1b943cf87a90f6205a40fe81d127860b7479f80bb07e60da478b824522de3bea107c32d07ae083c03b40f982c602d402f824f03da14f472a80ef1d6a04ec121823d0022024c06584b50ac6159c8b18cc127c659d43ce87a902d20e041ed835701f211ac339805f1a7a10bc19a8cb3135110be40a8387a182561a1abc05f047a540c4418dce866b0184b1c8946849f090c0f38f67047a03cc69e90830daa3d940d88db1066a0c2c95e8ca9134a093a19ac23d1eca06cc197c05f1b9d090e11e801102c602d402f8d3d1eaa07c40f582c31e2e23f41ab80f3048508f6008809300be3ad4712814101da08f472a832f0f22264c3d38f6702d2079c4a8432f847a3954712805f1d6a050400880cb11c20184aad82f7065e49c419a878703ce0cac3d88f671b9e07f42bb8f5f0c0e054c1aac00f0a190cbe02f8eb51c4a0504aad82f7047a395400880cb00c20cbc0fe833503ce3d9c23e85771eba3d7c22992ce866b017c4708f5511fa0b0c0a88f17068e0dfa197c05f1d6a058c11e8e55016a1ecc4b6832f077607c4a09969f130e222a197c05f0f6625b411e8e551d6a01847aa81e71ece11f47ae8da7111508f671280ed00be3ad40a0803902c6004404980cb008e02d469c811503d60eec11e87b10f661edc3c3879b0f4e1e4c05c916300ee05a433986e512e60b7411d828119921f8a11ece2501da017c75a81410022024c06581fd01fe1e2c3d580b902d205ac11e879d0f263354aad423d80220a043398163016a017c08a81eb077603b475a81410072024c065804722c601dc37282dd278632f43cb823b21361f8c3e783f3275108ee25a823b047a1ddc3b28443084e0ffc108c4391eb903fe02f8eb51c4a050403087950f3e556c8b1807709ee0bdc1b384b5065a3d7c79f815f0bf61432008c16300be3ad405a8d39196a1e2c3c487950f3e1ea4008823901fe39540f5813b22c601dc1dd86e504223894aad917d14e908461088f3f00be3ad465a878912da0fcc7a78303252a3bec07f8e550f161e7c03b832f22c61b940b180b503d60eec0f6853d01de04ec3d480930196011c4ab8a7502d20d9c24d824486070aa44454245896a1ef4030803b10ba1dd41c684f90fde3d7c412898b099211147ac421180be3ad465a878b0f3e03fc72a8077065a458c25a80ef027600443c3878912da032c02381d10daa0c5c77d803b27a2049438c8db11ed2245c1318766824b3d7ca018f5d270221ea07fc01100be3ad465a87870f6234f4108830303ce3d9c1228f3f024a03fc7af8149066903fe07986b501fe0d54368424580be091475a43358aee582a181c2110022017c0b180b503e223f41ab80f31a7a090e09292ef09be4e1436842118022017c75a8cb50f161e5471281412ab60bdc10888fd04830544a18421180be) (q (ReplayFast.packedGroup 6 0x4764502411b8cf61cdc3af813d142e193cb20888f107a27bca8285f122e228141db828b023504f66388a6a823728e495588872172046c1d282eb142e4bac4f7411b82c605f479b8a5a81ff0a2c8c9956b01ab058c52d96d1147102ee07d91ea816b32a4278406181e604c4a4684fe804701840118df3035a3802030c0231be602ec6f68dd7016a01843c28dc4816b4f6406982a3000d01860288dcb01d600e409d80b5065a557408b82f700c21e8205ac039017637b402a8dfd00a637840288dcb00de01c41bf82f7021659bc3cb84c31c6a37fc38c8e04804702d46eb81a1017637b402a8dfd00a637840288dcb00de008c6e2912b1bb2035407f94771c0a176445185ed076224a207fc02500e6107c6e280511b96014c6f0912b1bb202ec6f68309075248aa06ac0b51bae37ec9f79388816b035407f8dd9122258fc6e282051bf602ec6f680b5239504161fa800681ff03fc6e280d52c7d03fe0298de100a244ac6e540d580a637840288dcb01fe371406a93d901a6001c14f912b1bb1035617b80511b9603fc6e2810b0f2e1e4c01c813b00aa37f40298de106a238d470281051bb2046c3b8805301aa378208dc0551bfa00942228154820b0bdc0288dcb01fe371408587970f7e014c9348de081ff03fc0298de1017637b418b8dd905ee01446e5813b00aa37f401293ed1bf6111468940ffa7b206c4700406180a2372c09c80bb1bda01546fe80531bc2008c71a8e0500c21c6412b8dff1bb212ac0e8406180a6378402a8dfd00a2372c09c8e351c0a02ec6f683510eee111c03040bb80a601446e58983020a046c05d80ff1b8902ee0b48d9d006e01546fe802500e606846eb826d0176111420e8dfa8177041402980511bc2372c09e80bb01de0fcc6e681991be506860d38e0082d3068c0d781a11bad046e0b48dd902360aa414f8df307e2001a08dc2f7004605a46ec810500a601444c18de104b6372c09e80551bfa0d446ce8037038a371408d82fd0f4237cc14e800701a230b469084451c0a0746a3b8dfa838b0bdcb1f41a187e637ca0b4c2ff05f637146f981b31c01055676a8dfa820b01546fe80511b96130c6ff807300de12d42638ccb1c0503fe930811a81ab095412c800701ce1a7c16a40bb84b60ccc62240b58956018638c8dfe80bf003c81b405d80964632008d385036d001e02f8f5f016a004471280071d6a017472a806110ca1e747b2819512da1e4c3d481ad03563a147a78db1011e33244ee8f3f1eaa33a455a401180c2001c75a801102aa4c6205ac0071d6a039402e8e5500c2130c7ae84530915017e0038eb502ba00442ef400780be3a140088007231637a2003c05f1d0a001c7af801103ee02d472a924b01fe26a205ac0b51b6202340038f5f00be3a147b2819b1c4a033c008855300c203ac05d84b501f2046205dc45f03ee4f9c6e440b59eca198402fc0bb01fe39540778049000e3d7c0af805f016a00442a980610e323da448b81c527ce12d466081190f420ca477d827501aa37a4b3a920127c503fe0038f5f002234f40d040bb80be3d940da80fe80bf001c7af801100c234f46d8805f02b202b472a81c50176143202fcdb1000e3d7c0b48e5500be117c0038f5f00c202ec9f3405f9e7e389405a81691caa017c3c081050f3e01da0b4c163000e3d7c0fb806102a605a40e2c00725b906860a987050e2223c465d84d3198d05a6286800f036d04169e78780817703bc0088553096a466205ac011016902b60ac94e1241a03cc841907309a633da02fc0071ebe0044030845f018637a4049939f015a36c2003c05f000e02ec0fb8105130e06da082c0072d39017e2818007017607dc0e0805f0a3e018429d400795663d9405d81f70362001c6e780bb2a31001e0d88db102d202ec00881f71b9e068472a80ef038a0e0400381050f5907167a780111f7d0686079806682d302ec77a40ff83ee373a05dc05f1eca06cc27a801100c25a7c22c95b7083a00942448f25216e1bac2b8409f8f1e49c202fcf670022017c25a84bd1eba130472a94e109ea02ea02fcf670aee004402f8f5d088e027c05ac0cf019636c49468de880bf3d9c2bb8f6509ea01840088a530aa6011c02f8e5509c202d405dd43b2d3d02d600880611a7a48340d9819b270a30346828f4f1d0a4c54514405f8e4a02d2023c7a50f361fdc3d88a5509f9004603080111bd225e40b48f5f008e39540088de901763a140ef8f670982017c75a8577034236c406781c51eb902ee0088de901b6017c75a81a11b62033c07f896d02d23d7c0238e550276012403080ef12f23d7422384c3280632bc3d085771ece07a477a96351ed20ca405d40ff81fe068600893c51bd103fe3d9805f1d6a36c406780ff02d23d7c02f8eb5008e395409d80111bd207f447e857703d23d9a07fc05f1d6a36c4067879d0f6605a47af80471caa04ec0088de911c207f42bb8f6703be07a47428f551dea01dc047832d077a406489980ff0f5505a602f80111bd22384894815902be3cfc47e8e25002237a403081dd03d23a147b38979008e395402f8eb51eba131c432966f0f3a0bf417f896d1e9e02ee1818efa808f00446f488e1008e38940a691291ebe02ec0088de903ca3d9c02f8eb50aee011c712814d009e238406d80890886114c7ae8125897a027a05dc05f1d6a011c71280cf1b62) (ReplayFast.packedGroup 6 0x45422c0c0170dad15be00b904e8aa7005c4314515802e404a281c017216d13fe00b90a289e7005c84744f1802e40ca26bc01720bd132e00b9058898b005c82a4287802e0a1a25dc01720a112e600b883a8923005c26b448f802e4132117c017045d123600b903e8907005c811442f802e3fc2216c0171c31062600b8188884f005c71e42b7802e0ada20fc0171bb9105600b8d9e877f005c6ca4391802e361a1c3c0171b010cce00b90f285eb005c6bf42c5802e35ca113c0171ae1077e00b896a8343005c3dd4181802e18ea064c0171ad5022600b889480e7005c6b44071802e21f2037c01720d900ce00b803280ab005c0444051877e0ef4546404f8cee1922011c13b029239ca00fc64d2ced005e03784f3002e008c00f804f04062302027c04f00a20bd200fc01709e601bc011801f009e014429e8593118215640f589b1077621ac4ce402389e6007c03880230a7a162c2ae85850aaa231445e846b2b1a364c0d04023809e13cc038802300de15d400b805500a213ac2d285971d2e3bbc9818e7880e3168c2c884c480df13cc037801f00e2014400b804f00e607b485988990ed244fc45c4073803e01c42a884f30b4a16a402a80511fc639ec7ed407189e6005c0388427009e01440f688bc80e313cc037c5910b161614278406d897212ea029c671058a0fc48b240178192060400b855903bd005e06481810b0a058c00f8017118a05c42ae89a112ca26c41e0965300a5005e06481810b1616142c8853d02c6007c037806d00e201cc11380170e5613c446088bd0a2a20dc92181a180aa01444ef83bb078a06844584227819206042c2859103c205c42ae801f0666007c1e08fb88303089c0b88173019214f40b1801f070e06044b243878a7a1234814876f085a25dc4188a2d070e24d2113c0c9003e1cdc2b781df8a7a058c00f817d030222d2064c06f00da0154028822703ee063c0ca83910192071c09b820d09d616a427888c081930154027805103be38bc7db8e651f5e37d404680c901d604e4263847d24f202e21c8c01f13b605c439b83c709950cce4ae8bd912c1089e00f822713b6089c00f8737066623140be841507be0e4220ac06d00e614e4245439180aa013c7db8faf1bea11f445e4333844e058c00f8333113e010a199c05500a20ccca3c88c08667007c36e849b091e22f2113c01f00aa0144a7a817302e20eec113892512ca13ac4b086dd0936123c4ae4227a9ea05cc0b1801f091a0eec1d688f5201e1aa48d94053803e014c929891f07720eb47138c7f07223c844dd8227046a3c0200fc01f02ca13ca012c1972c35007e279842f003e2562010cf2306663dc200fd6bb22d6105433b8021003e0094238862d0319105633b801f004a105411e84710c5908f629c823c882b59ac37786e7082a45ac3f0946109220eec29e83d9083e22f445688c1090622d2217c4f3085e162c2c284ff09e226da217c50309e601bc036804f00a201c403988d5085e07b44e181632da22662281c4f300de01b403880730406235227fc06f00da01c4039855d11a913e62b2804289e301540288d8c812b0f5c04a44cb92160f0447244918b5a16bc4e8448391720a0433995770fe220d491c911d123d107e0298051083d089e1139297198910b60c090f90ede25920d0c01f004a10b40d0444383760aa40dc443d8be24e32217c04f00a2080cb364427840622f220fc37512110e1e02a80530cea52421c2d11f0e690da632b968086c311ac357854110990d5e2a09040866b1afc319432faafa2782181c1bd2c9e070217fc3ad05f759e439842c1aaba132a04ad04704060252136c6d51e0e1b4212bcf4b1e8e15dc754424fa95a211c64e4245893616bcb0a424391660c8a11ec5570a6614c431e86c1265d08ee00380e52591083e94f8cf8840b0ec41d6820f2b323efc10295eb22720844580420f841e44e41d683b114f2348c0b68b0c841f083c1d883ad2bd608ec5868bd31f7d08ee1d883ad1606249c58042118cae19bc2a4913f111e221c40788191fee40ac24190e10e7623b416086a52c51083e7df82058a720ea42ac820302e606f457d81ba83bf3b640c88db883bb0aac961871a83a319642c041c582e2366a0d0c6f9192e269a0ccc1bb037e05a606e820c827b0cfc276411b906a227443940ff929613748fb40d58ac20c3a021c0d5145227bc02180ff0eae05a207fc0d5145227bc02180ff14ce046c09e8a0502aa05a64878a6882ab1b5437387270fc251841ec837505c645c491986131866133c1af88d10a1904f61d688c705b648e43f7910f2b4e224c52992ab14d2518485b816d181e299484b8a5a823727bc06a83bf145103fe4f780d514520efc4f780d5145228e432b94af140a44fc443917514ca16b4b188a468087035451489ef14d603fc50283af0086443c44990cd147103fe53589ef01aa28a463f88f7142e194c1dc837505c6462453240d5918e046c37383b701fe29a48a494610eae285c4f780d525e20554831813d06d6296c53385611b021b8c11f866d14a6291c6a28897117d055606a86bb232904f608d83b7118e03fc53490b714ca518429e87570dce267c51c411b91ba03560be80d481ff046c5359641110e42e407f94ef24ae14f40aa40ff942e04f41dd89ef2d5e03fc502415582c605f49178a5a827b285c6f189ef2d5e)))) (q (q (ReplayFast.packedGroup 6 0x15d400881db0a3e15aa033c0111da2019c7cc80c52e9a02647458f8d04b613946f985c1028238b40e193ae8b83255c1618f23068e212212dced100220314ba68e8b01323e343cd8f9f029207f43d88787025e37cc049913128223d3c7918279068e4d44977412f83ca4a3440040c580ce3e64008812f03ca0312097c0671f3204bc7cf85c11da200443cd835104b6417479d412f80ce3e640088153282a21241559423005e4bd409790db10463e342c595dc89cb11540f28439005e4ffa271c3f7000d019ea09806684c30d1ca41406780223b447cf814900ce0534a70905d275e50140f28f8d1d1637cc4ab82c31e460d1c64040679f3e111c768804d00221e6c12d80992ba63b443cd8f9f02920044ba68e8b03fa1ec43c38f8d00ce07946f99131096e3d3a033cd5d00ce25d212dd5d309c63dc4130825a89c73e7c71680391da213660a484168023136427287990022138a12dc25b1e0517de7b88e2d00724e4c0738fa704d21dcc3ea95d32b6e4a142dd867b0bf9138e72b95d280cf1b4cadb401180221e6426c8ed109c6001c1f78f8d00ce17dcae9401180221394095855d23424e7a008c79909b23b4400881e71f1a0fbc7a784e3896e574a008cdb71aba25d400881510f3238b401c84d91f3e138c7cc84471da205243cd88e9233651f47c683471be63c8c046941107de1e2c7a7805d082a3e9a3ccc4e509be3574079809d0f311f0e7818cfd21051e6e06780cb1b6e25bc6f94799829a03cc26f8d5d0bc604b43b8c7a72105178e0f38f3a8b8317042f147678896113c22385c11f223e9c7cc8451288a4e4c93a84888d4b10ac1ffc3ff27d904962bb84470249195603285aa88bb032c132d3c51be5045e7688f71028e00e43b887930ece1e6c0a98e6301d6042c7318ed11ee2051c1b3811684b73dc46ae825b04ca09a47918f4f08ba3e9a2e3c1a71f451706223844b1f32100c7c845bf8bbe51b20d0c273034116f622f85a5243914462cb81ba89df038402a44b784f2116407380748963117c3cc41c386860d1c93790828177070c05d439388fa027a1b6c549236d0cae24e934909de158c4ba430186da07e41fd42f984f20caa0fac3b1141504761de83672b35015e02b811d03e9015e1c9805703ea2eac17c85c10b7a0ec4397888d0fb649fc5b290e914810be61c98bab00ae07d417c881d111a194c95442f98ca60be42e3882d111a4aa217cc653093212c425685f10b5a0c0417c872f111a5d1c36c84b708d62faa25bc6530e5e221c85c888d086a0edc27a84990b7616b428794f70a22058c29e84b7232a3ffc5fa95790f861a940338f8f039a058429d439380ae07d432a85bf0726221c986439383ea015c32a85bf0b820e4c2348473101e223c42343938b5a12642e085bf07020ebc397888d103a12b41c9862b10690e4e16d83af0e5e223485c8ff5096e2fd41c990c917d619942a08c0b01e2300a32ac65505022adc32a862b0c3e40c232ac655107607d2423c3af219920ee1d788608cab07d416d902f0caa0ebc41d838c8cab11a432a903090770e0434a47b98f721dc208ec4190caa0ec4980872e80af015c0fa811d11862ada41ac6951a2920a61db94c48fc702acba2411d8fc6015c605850f02391f8e02b81f50fc60ec432996fb17d51f8e3f18c0280af11a402b41f5adfa2c7a06bc1f503de035c06047eb8fd6280a40fc5430085202e24e961d002d1fde2c487f6900b1afc042864c8fef160c30d479f8be2180c42a8a2c8497092c554879f15422a641088a9a8f3f092c3fb8a9d15362aa485988990ed21e7a3fbca9b13ca092c55480f1154e193cb2490c3153d1e7e89f8a9884972a6c3fb8aa104965aec4f2424b8fee2a845538941100a221c85c87f715421d643cf8a9f0dce092ca5d853d153a27949dc91c72d7a1d240e6801b2b9d1fde3cf8a9f2b0e20dc44887f7100b590455347f78f3e2a7c2818aa310162a623cfc8050fee27942b29461154e0c3c3cf8aa0900b27942b2946125722a9a3fbca9b02da2a9c3328a990fee1844afa8635040a4d7cb7883690be24b9c55147f782e627923f8cb5f0a922d623f1c54117d51f665cc8cb9036d1f3eac38bea8f9315045dc47c58a86153c5f347bf8a9e2ec2162c2c50f4d1eee83495cc86970b8c36a94e119c60d2c83547a986e208c44c847a78df233da23ac4191b16203c92a902108e91e965cc81128f4714ec7f2479f8eb21e5e04a885a8f23216c3ac850101291e3e0b986c48f1b0ed428a44d580821ba430186d518e61c7426a92d3206e0df484f4427890e109c943478987b21f823c2c3ad114d1ac616d83c107561ac4b3147818cae32323bec1530bad1dbe2a3804284db2e64a814017802e09b23b2c01712051b1600b86c48e93005c4e54725802e207a377c0171a510ace00b82b280cb005c032461b802e186a36bc017109d058600b81608057005c01546c9802e3a2200cc01700311afe00b90388d6b005c92f4609802e1822357c01727211a9600b8e06830f005c0c3439b802e0e6a330c0172c79193600b8b288c77005c5bf41fb802e07ea319c0171241134600b84d084e3005c138407b802e01ea303c01727d1177e00b92fc8b9b005c2e645d7802e34c22eac0171aa509ee00b827a8ba7005c42c45c3802e256a2dac01719dd16ce00b89688b47005c87d458d802e) (q (ReplayFast.packedGroup 6 0x4c00895d308b249047d1848b01ca4eec0db40219f4a15dc05d8ed08003004c7cf80471f32111c0088e2d0042000473180eb01e9011e00980112876574a010c0131f3e000473184c31f3212d400891b92ba5004e097801108be004c01081f7005f4e7c0db4021a7de3b42009c013032a3e8a009c013096a000473180111c5a03ac09c81190f3a25b476880211b6e033ca1f86271be500860cf8fa28027008400980e50b1d004e22f850d27ce004c7d385cb1b9d004e7b88ed1016e004471680011cc60124134802f022e3e44224801280433e8c0cf8db71f4a06540108f9928763e440cf8db71da2033c22f84b127ce00bc6488fa6805f3dc40088e2d0002398c024844d04d2045a010ced1019e0004731845f002238b407581390072131c9de87a127ce3dc46e780bf0b963e9a009d1b91f3100462e380130002398c76880111d1600842ba80b727f20cb43fb8fa280433b4401080111d163e8c0d88db71f3e00047318d5d008e12d42618f9910f6114c3748439005e102c04e8f710e460fdc9c98f4e808f00048e88e6280433e8c0ac84b11da20004731819b1d1612d48b1879d036225b49e98db680273b440008e631f4a004c2ba85771f463e7c22f819b02b2143474584b524f637cc06d882080273b4405b80011cc600849fc80128043011c02e84b51f4a000473184c71f320184768813b016e07f43db804900ce105c0008e63009235740108fa704d20ca47b88f0300d332cc93e4061807a0182033c0211f4e1134030d43b1f21008619680011cc61c6482d802080bb00047318ed1016e3304009404780024a6c7cf8ed10002398c09d804722c6004e745801183363e8a000c00100263b440088fa500ba15dc7d18f9f02a612c202ec00100ba3e7c0a9943900ba04bc7cf405d80263b440a484f5000201740088fa500c2574c8dc8f99088e12f473f882710061a92030d3af2466420a000cd5d000201847cc84e709c2019cae9908301e61b5404e871e80cf024c030c0131da200047cf814900223e942bb84b500ba111c27e88271006254c21583ff1f21000626d8f9909a6137425a80131da2032c0338fa308be01ac09580b7000211242228fa71f22108c30685c88003054c0098ed100023e9c38c84152049000622f804d02a601740098ed11aba01a47b88061003238b40038267131e00043c38ef50172078c6f9406984d2013402e80131da201a41fb88091e9e10c407393290bb23c8a035c0131da2136c7cc84b500ba3574056806b27ea41ec745802f18de4fb47d38f91089206dc200928d08ba027c6f9406b9aba134c0a980131da2117c07d8f71015a137426d8f990f4e03fc3868fa707ee3d3c3be80e726524df41398f2300d6176450340ff82a6004c76885d309c503ee3888cc701fd019e0098ed11aba051c0a080671ee238b4095852a8197357401c803b0f8638b2033c15300263b446ae814702823dc40308e2c80bb00447d2805d00ce03ec0a184db0b2e047c7cc847d1be6075c06541438026017407d806700221d942d580650df2121499a95d2823f017407d806700223e9426d85971f3211f46f9928d231606fa07dc067002600447d280fb023e1d942d580650a721a04379875a823f017400980fb00ce492c28840fb80ce004c0088fa501f6075c6f9847d1f32114c21f811f025f165c7d1411f8eca16ac032811f048e10ba07dc067002601740088fa50196165cae981b723724f147cc847d1be5032e00981ba80cf01740098067036e49049cf845f2ba5019e03380cb0022076407d817322225af486f8fcd0261032e033805d00263b440088fa5008615dc7cf845f273e492c0db406780263b440088fa500ce032c7cf85770085032e03380111f4a136c7cc847d018637ca033c05d00263b440088fa50256032c2bb8f9f08be4e7c03391bd1be5032e095812100263b4402e8e2d028200e400880cb09b6019c7cc8df3016e036c8948ea503fa09542d987b71a423e9a065c6eb2ba6032c228907f1ff6473a065c4e9093e4fb205bc0cf019609946db405d829a03cc0098ed100223e946ae90830daa01747cf9233275e1bac38f871b013a13847cc8125018e170a02ed08300ba053400980111f4a357405b8f9908fa37cc0f191291e760dc403040b789b6508c424840b19f501766ae94e100223e940618df308fa3e64270805c8027004c072812f1f46069c05b412f8b3e3e8a062c2cb0f7102ee07280b78bc2574a049d43b1f31004e2de8013024e04da009c45f1ed6031405d8e8b0b7a137426d84b5029e00447d2812d039607346f98f8d00ce004c2e38e2c802737cc04980e508be3e64083812f000e0afc06680b700261e2c22487951f4e1ad413b8f7128023c0a097cf9904f209ec190932903424df47b88fa71e4601ac1988af8802700e46f9809304aa013405c83930f16004c3ba81431ee209f413c826f1f4e376c3e58f22818b16f4095813680cf00447d2847d10923e6202ed4e10ee24832008c011039e164c3bf40119da21e6c00880670aea504c7cf8767018a5d3404c8e8b1f1a04bc0a8814906a237cc1f78f4f04f212dc073841500ea3e447d3803d03864fac3c5805d11023c8c131834726463c0a0e1c2c304c23c8a062c5e3018a3dc476880670aea504c7cf8767029200443cd94e1036e25bc1a883f70bee3d3a062c0671f46) (ReplayFast.packedGroup 6 0x8e08f94c30cba192c953882904d24bc414583a505e601a4058803305d647ac35d94c90d861b3c27f8207077603740f1820d09da1c84996840f26ca08243ac8609004605948548c1c80471fa401181650cc62de43c087ea841b169cad541e3826e18c208fc28b04d20e9417594c900d2096c08f826929920a2c1d282eb04b601a435d86c303c6020c0ae8209253e1c843068e4683c70a2c13483a505d6532412d80690d761b0c36780dd041a169c390820f04ee0ccc0f1425b82b6228a08fc63104b6047a134c19100d1081e103806884b709dc15b420783224992034c06902fa13fa034c18900d209a4285820704b6169c132c1710379096e145818900d209a4285820721c64d0c156825b04c909a60c4853b28de01a407b828b2c3614ec8719343055a096c3af826582e20e940df8311023d096ea6588a2840f166c21a817129965a5a034c28b055a586c07b80690311071e2cd816080d301a44b385010d0101a62e48068831716743af406980d2062c3af85a71d7d062e000818b000d01a6395813700d207020c4c0f70516586c0c48207038e1c8c2d4875e838f0ab49a1828b2c360624103825b01ca03dc002831b02b60e7c1d28055038e1164725817d031e16a43408e3a84b70394145825b000a0c6c0ad839f00aa23cc958425b8dd64c4439184e90b524d92103c18901ee0a2cb0d820726221c8c12d86eb194213b4841875f00ca070212dc189040e0a2c39180f72c361d7c0c482070516586c03282ad268655e41d2817104ca096c153426583120a2c1039579074a03dc341839e840f0a2cb0d9343055a1cac18d83a5040e099449f927d038109962d58488840f0a2c9a182ad06360e94b0d806501d10626145961b09120ab4145961b268609dc23086170dd2081c03285ab041e1b3c1d2817126860ab413b84610516586c30b86e923f603dc10380650b56083c36783a50e2a0994115818902f21bbc3408ebe84cb1cac9a182ad04ee1184145961b0c2e1ba407b820700ca16ac383820f0d9e0e7c38a8e1120fa08dc68f83e106be32a412dd4e10381087671b82fd1ef5083e13b872b1942083a103c46104ee16fa0f5c19b03f5008e0118a4083170fc47c041898316062429194d0831b1d940bbc0e903f503de37380f682070c5c8d340fd8a4614ea07bce110516586c3a68759091103a60be853a814b055ca98409983e2010a027c727009d008e1fe854d146d005600a815b01320294376802306f610ba052c75d002a056c105809901fe008c1bb842e813300542c9946080471d7400a815b041616cc5978203004603c48c888a3054201e42cf85932b6e14bc3408c6880eb4cac5f540158eba121c24281df0c36008c04c861500ea1a7c34386930eca08a400a81b90376026c1db80a52d7647fa052c0f1014a1e242b940a58eba45ac1f091fc802b1d74243848503be026438786870d261c0c3b2863b045203c40528cb901d203dc0c68103002a341a07bc17d0ae645341ce900912f903a63ae8487090a077c30d802301321834adb80f70ec90266243848503be008c04c868f04d203a207bd6bb03c201ac0b8827e81d3186cadb875d2bd102663ae8487090a077c3b2853d0c36008c078809928fa03a40f2934c81d31d7407e894d1c7203a47738eaf1dda099c2558ee301ee4f141a740e98eba3f843ae8575040e03b425580e91cee3d8c7e480d3287633042618fd681d3113c0748e531eae03d4a1d84c31eb503a613380d301ee3f2a04cc75d29aa008c243848503be186c07e809901d103f601c803d060e38cca1d804081331d74243848503be186c3b2802301e215d4ba6934d02a20264b5d8d5f0262241c07e83a704fe38bc6fa8ed91d1a3ecc0a2895681d3186c3ae8fe70c3603a4133826304ba3be48b78f1081d3186c4a6875d0aea03a46d980f70c3657a207bc67b287656dc91e85bb1b7649b2074c94d1dce371c7578dd5089e03344158bf7287629b2011c75d01e2055c0bb8487090a170c31d81df165e186c3b28265004615cc33b825a8047055c3ae8177090e121431d811301ee03a40138661085e09d403c95b72a62170c0ef861b1abe0dac18380f110f653549d782550aea5aec06081eb07b60e940d787c71fce008c7708bf71c2d05de0d281570eba44d421740239c12008c0bb844f09b105de6de8e6b27e63a42011c4490046105a00ac17702fa087400a427d825e1c9213dc3df26cd09ce28484d084cb055c330953104c909a603c91430eba08a4a148e9905250996150853484c30efc650425b89a24a1a123c58b28c1086e1a5813483c708cc8e5860f0bbd072e36e849b2392221c39a86190c3a468a0e1c2030aba19520d8c5970b3e01920d0c6e71f25053e2f794b90bd5053628d8070828f3f047e284451fa5050e2d682db092e1de441d41339e523d4c15e8df6825f128c207412d809a012c796411f8d7643ba08cc4b324a9045e394832a81ff1b5440240fb8d76086a065c729101502fe2c889b281771f949da40b98dc2133205bc6e91ea1029e1a480a6813f1abc6ac40978c7a025a01fc0cf007d024e0db93bb038101ae7d98e2f09563ea2033c4150bae1c8a030c6310d761b0c13d871c80bb04b409984a101fa330a023c5432e35008633d834480271bac007871e802306e418a81bc800300042ba80131f3e004401080010aea))) (q (ReplayFast.packedGroup 6 0xa6a05fc0bf0e2e00240b9875903e608147cd8b750085002604c86ff0e1609f4004843305de155c2b281bb02b60662219c729173249f2177c75f0b2a06ea004c27d0a6614c41538215094a49f436781f3040a1c5c0048e411c5509f604c827c853727ac52b8a252952280213ec59d091107ce28a8099031605f427f874724c9067690a81f2822f10cc08b40a784ce4eb204dccf3036d026604d80990eba432c245409b81321a8439486ff0e161c5c38a837703be038404d88c9022e127419e836b20fe450c99282ac813702640ef80e501b603841bc875d0eae1ca4385871703f6026c63a8cc70676029c102836b087e1d743ab87290e2e33cc0db809302e604dc06e409b894a148cb4b40998d421d743ab86ff0e161c5404384592286026404d92a70e161bfc22c875d0eae1c5c229811701321ca42fd857102e61a5c3458649025e06746798cc705de1c920cec4a50e49026e3948d7d264a0a2429385b681331c5c38586ff010a1d7c39484592286021c38a8099063635f4992960f005a0a2408982050b6e148471540998e521a5c34586a10132026c04c86a10559026622c84530d421bfc38580990e524dbcb10802704f90266042808706fe020435087170eba1d5c0d4829b036a0674414848f04e24fc410f919f068204dc62480988137026c1578289254e123c0cf8070881b1bdc91a94e107be41c213dc37504f60ee491a42a7881a129415342b38ad243b213dc37502ee09ec238831d06e612c213dc471063a0dcca1c837508e20c7464f837311b21d5c37682e30daa1c840fd8613056616cc100936104f511c61ba83b91321117617695668687156c3ac845d0a02080c1ec820b128a0d0c433966b20dd117610185010eb2156c8e386f122c2082469d444985b6226c44c88790ed25a22223c6f10eb2156cb4344458de65b3221cc3ad0e660004218c3b9141110ae2ba853d0aae156c6078a5115c6295a211c75902fa08f2207c75902e608f215cd641111e20f440c864f0a824d6c15c86ab2ae9102e0d3818f0a69066e1ba92472992066c0c7950687db17d433e42599d5a0fbc12c42f5810e467a113c9b905ea089c1f683f71e8105160a081451dad10065f583fd1812151427b857b12190ffe290858c877f3ed47dd85771dbd0e960a98cd28743014412583c316990e761e78f1a87271454b07817d0a3a0e421c5cecb07ee3db21b8cff723e21de21afd5ef04950d2e1e083c704950d265178a570c522822183d33f0aaa04041834345950a2c9cb548b18866757bc4fa43318b3a001a013c02d004e32e403843238b120c8a195c4690b625b42194c3b90001059e3bd8320808b11a424c80450e5e058c447888d101e207423b8167095d0c8e2c1806482031b3c176810109ad0076912801c8643592493b80f10a724cfcb3d8fee86231bac36243078df232fa135c46b0852152c8a3851881b318fc13580d90561089e1b283a907e626e2099c22702650bf68fa821e85eb26e475c83e907de3cd2165c1b1091104de46681368587151c2a48ab8857f1f245e742a788de00ca149c2c3172a0afc5bb82a7172603c414942c394320afc5bb82a72d562e4a15fc2bf09ee0b0c8db8b6085870afc2a28b6c857f2e2415f8b8114320a9c5c995df2d762e5215fcb8914320a9c5c9954516da2d8436096cd0c822e52153ca19057e0a9c5ca856716ee2db42af892717110afe95c8b89054e2e543ac89410eca2a4c10582c921b2001a15bc67b0eb2250404a9216854f0adc1538b5315ee0afc69542b794320adc443888529962d4a149c29317110a9e15388990ed24aac57b42a794320e2c15342bf910e0ade7fb8a19054e0f1c54942a78cc65bb439e86dd16ee0a9c5c096f516d90a9e5b685492c922e22149cb6104222db213cc501038509de34286910c9109a602a85b522d9096e09c821c84b30f9c76442318b0a1d6a113cf131bbe0aec6f341eb8eae237a012c02503130df40888ca682ef1b54919869b12910096012837b05ca08c41914025804a0b9436a872b02ee1bac11382f511921b4424f8188831b519c02a41898e5605e40c484711a1d0626375825b0e3505de01282e504b251840bb84150d420a2cac89075074a17140c6417784b25184217802505ca06241ba94cb263205dc1d0418984b200940f580e1031107ae1728ca704b2518421780250b665644a65931903d60e8212dc4710b6d096621782e50daa1cac0ac83870da21b9c4aa857082b315a465b87e0804b0b9436a872b29960094835905302be006413a842f248e1c1438c87170da2535483a83a51a9e0f848bb9749099e32da012c0250dda1b9cabd402582b21b5401286a10ba5009617291950516009211bc27913010876024803919ad083613382591e65081e24b8871085213dc40b41e3911a226c80041cd903620747fb888d2001068e3ae80150e45060e62a805718c504f63668422826f567c518411f8d9e04f206ec4eb1a2e37bc7c196851f1101a69bd823680474fbc0118207039a09a41ea80690516060c27f82030b3101a61458023040e07340c1820300d209a427f87a280d3081c01181cd04d253241ea828b074a01a40d182eb09fe0374a62825b22de080c29d856d1cea38dc7bd8f2f043a44b206ec2030ebd008e1458269074a1aec03494c90d860bac06e802302b6412c9cc81371a31) (q (ReplayFast.packedGroup 6 0x79c4e68fe5130a049415e8fd90bca3cc2049ce79024e048409581cf0dd60394038811301121ae436984e908a257a2044c71f0d6a1c6a038c6d50d7e468438f403395ae194c697402781fa328200bc5870a76002603887170e161bfc0048033002e26cc1dc81fb011223240e081bb05ce02cc20f81170c75005e00483b9004e01c401987290dfe0ffc28d8cf3012602cc058863b1286005a013c071136601c401980090dfe1c5c1dc802729a2032c0fd4027801201c437f870b0e520ffc01383b9017e0c6429b819f1dca0ab205fc72909461c940df40a98d1a0a5a04cc3b509fd022639483151732027424e81fa810b0c4cb284071801201c438b803306ea186c2c88085062a0c5c64c92a70a6502162c894d1091e0ee4014808480e300243ae837b1f9d01ae2ac8552806700241bd80890eba00cc07182d4806700cc37f80090b1a0a9c31a91d701121bfc00480330b1a1604202807107fe0dd438b83150f1a0f6431c806a811301c47cd403380e23e6c004803301120df41bd92f30b2a14cc1158ccc811300240188029034e06b4042c22b0c0d00ce038800906fa1ca437f80330b4205a4889897b035a0654156810d029a0c62019c07100120df437f80330b2a123a019c72902d2444c1dc82ad062e00cc18c4071810a18dc31f8647051201c404481c90aa501c60428647051a0a240b98071001215940c587290dfe146c18c81ad0d4202a2042c085017e2ce437f80090e52021405f855329a200a400b87150c6a14b406b87570456026495683b923ad035e00486ff010a02fca6887290aa600a400b852d0e160dd41be837b25e632fc68680d72ad60f6a06ec5a91dc902fe00486ff017e149c2c640bf8ab215943af87290b6d02a60d582ac810b002437f83ff0b421ca42db848880130634004808502e61ca438587170e2a02a467a954501ba06b405f828d2542056c19d814281bb14d4236846f09e6056a05fc0090e2a1c2c37f808501521ca467a80bf0cb61d5c16b954507520d940da81a90ac6147410b8649044235dc32f8675082203720a1c6b7033903760a180dd0e62223440e87db2302598c08f40dd828628b4398888d2b4e03720d4c1732a8a09c40add0cb0bf6122a05fd54502e61d7cb6c85650bf62624afc8531017e18d432381b51aee0ac2054c0a90a7226cc0548521094612943928729037d050eaee815b02862b820adc731110e3fdc14d4143a5222f5a099c6dd2d9502a60d484a30012129439286cf0e161bfc394826d010a05cc2a980a903720aa410f826f278a467a054c1a9001202140b985330c7a154c01484a3094a1c9424e86cf0dfe0d940fb815b0406080405495c50ebe08b40608133068e0d0406b413388ca0ea4670821f04420a740a183bb2bba04cc20089071a4e2b9a099c13319ba0eec53f89070d62092a099c3bb0e721b7436d81331595050e13e81432676387c14dd0cf187a1cf20a1cc5d17ae30fc62c8b410dc2050a13ec27d05360bbc8d88bb518550bbe5998bc518862b3c32994ae85370a6c1fd95f70ffa28b4620965b15950a6e2a386dd1c3e1cfa13ec3fd04fa0ff42be840084fb2e8c58b8b0b180506a625184a50e4a1ca404285650ab2149c2db875e833303448a040858e52021467a82d7001206341d48199035214f413e85610eb21d5c021829b0e62221c177902f0a2627aa177c8910ed6407c021429b945e288c4938a2484fb04dc13e8a3114160a3e39989f684fb14f413e89fb0496248c3e9970484fb14f424989e11852226487089e883530bb4afc961d091e149426541998e52021467a82d7001206341d481991a0605ec0d481f3910e1cc20d4cff7205e59a451890d5141902fe05f841c810b07cc0d4837900fa021438586ff0e5209b4251818d0e2e107413e87590eae236c021427d9a060f740354217873258820f9c4a3094a1c9439481f28353128c25287250e5206a40f9c5210a7226cc0dfc5b7031506a62518009031a1294392870b0dfe1ca4136849d0d9e0ea438b8033015206fc1a08249126e066409b81a90eba05941a4864f262e43442dc41a980861d7c2b88c490352444cb1041bf8e52340437f836307be06663ac89b28153228ca17821e8067128c2528725083e0a9c2478033016206e4054859512f50326064828f07360e9c236846f032f0bcc019418d876e00220bdc24b13ee278c8c789e0823f0ff45998211164103761fe8bc504222eb204cc5530a6228d429991010d9e56a432383d705f9002600487590132122205fc72909463932004c70b0dfe1ca4136809903161d7c00480bf037e06ec2ca85310a6612ec36786350c8e087c157826f212902fe04c818b0ebe07cc10287290e161c5c0b980bf0bf60c1c68080dd0a520cec09b8f8681bb02040b9845307be04dc8bc80dc817f002405f819103020ab205fc0a50132062c0e08099031607cc10287290e2e065c05f8cf50946107471540bf8132062c05f81011c9102fe04c85910ebd00260f980990e521bfc385871504ea002465c80bf0ebe062c0bd811f042e0c6c6bb941f09e6123c32e8379083616542e7818c823f00240b98099017e062c37f87290e1607cc1028cf5197e14a451e811f07be21fa08fcd0307ba3e1a05fc6ff0e521c2c0048cb903e6081404c87170e2a0d9405f85230a3e33d46bb941f198e047c8dc8d1702e6) (ReplayFast.packedGroup 6 0x416b5583ad028609ac08c824b04fa0a0437387571e4a518407f8bbf0a7a0b4c0829524850314fc853427d8daa1d5c9198c7310be2d445d88a2d1f2e2ef2135c3ad023209ac13e875710be2ec4b568bbc84fb13d4417875728c2217c29e90a7175909ae5e984f5178e518429e91b6823305a40a183ad075200743ac81190abe080c1eb91c70eca094ca6785a309ea1d642af91c7145a5aec2808bb7178619ac5e64119875a05343ac801d02d2050c1d483d905c60dd491992472462565c27a8247020e088408c8bda849b157c15b4169875a053432783ad2dce092a0a1c3ad028634940a68d230495050e1d683b102d2050cacc824d2bd6092c1a586712d7109360a19599075a0ec40b480f12bbe2c0a0a1c3ad076205a41268b072cd62c0c4fd8b012d5a050a126c3ad07622c0412686530a062c22126c3ad07625b740b442499772011c5d842458c1646e48dd41cb8a9a072a11ec3ad03e7074c0f9423b8eb208d600e85010686156c32a422d8da608a48a180790c1a3c9422d871d09f6473418c422ba69644fa10bcc2911320ebc8829103202107ee3ac823c83a70a041e68671220d064e4c882211a4d06463f080c38912007642d87e1003a030c530853903a5030e00e8759222e32c44fa8a73149a295c339846b0a9610a4061881508fd030e2a590dc80ff0644408401d8eb232c41878797029e00743ac8cb1061e039c964401d8eb2001c00e823d0185007603f81910039030e3ac91171962030c1dc82c9049627ac4f989ed13c2193c370824481871d6492c800119620c3c88b87271f7e1b54373921711e20774061401d80fe082c0c9801d297d030e19187591b1a10aa03fc759222e32c418786550abe030c2ab814f2666474c0b181fb042e01fc073824d1c41085e3ac8cb1061e19542ab855f222e474c0b181fb0eb232c418782c92592001a0fdc9eb13e627b413589e8803b007470841d38eb2155c3a887530d8220ca0e2c3b723b2001403441a987a654520cfc70b12e906361db9195299206720a7c6e70eb207142118727031a06a433c91c7247e14f40cf8a61143a053c52b86e50bf228220cfc759038a1b9c0d48679238e14f491f818d0846067c1db8001076228044fe89ff140624b488e41a9831a1d640e284230352074c16496e5000d074e32789eb13d2352c4f641a98eb207145398759038a29342118a61031a295c2a589f5076e28fca52911d10ee28720c6c7590c0a32c4280818c833f19e437384230e4e053e36a83b5194246a4253814f173245bc174419d8d7618c438d90cb0bf64e642da82090c3606ea0c6c75906861d220b4c20516090536510819f029a2eac0b4818d2c922e8c2a48b9c831b05a40a681a9175505a60cf818d175205a45a5819d075244e40e7c77b246209ec0e4c22b091906760a68bab033e06345d481691696067436e86db07fa28b4b06908d06d6003c21b8249000213c40dfc7090add06760a68bab033a5b2439d41a987fa15445ce419f829a2eac0c68ba91742067c2a683fd0a8603c45d1419f974205345d58745076506760a6970d175506360a68bab031a0ff45ce8c83216506365ce814d17565904448876b110e42e40b48b4b2bc62e84510960d09ea5954b248ba282d305a45d2814d17560c7c0c0d0d5049505a60a68bab03022bfc89c83c528a22ea403c822124fe1f5c3ed8ff7111a05a20c0d175029a2eac516920b0be242ec12541698e5e186499e414d9442050e0a68ba102861bc424e824b02e61e3cb6c8aff16964bac5e98ba882870ff40a68ba117a62ea40a18b9d0eb2249c5d1414d83020ff424d8b9d02d2157c5d18357106e22440a68ba90a0647745d241818ace05a60a69461175105360a1875902d1050e0a18ba1029a05a65d192fb173905365ce894102862e84327867b1a960ff451080951961050e33d92b9174625042ab865504960b2411d41278e42002438d4125860e0c8208bd54502e612940f7967b026103be0778b3b077203bc59d80fd179e0eb43988887205e045c5c39231044203bc59d823518a2349c5fe411781fa2f3c1d6832d1cbd04561da802481fb12fc077957b167503be1d880ef076e03f4a87800081fb03f40778bfd0cae0ec4397888d11261f6c3ff810d097e2e1a086c36724fe0fe411082c7105103f607783bb2236298a07cc6d30c1a2522077cbcf29d20ec4a4e40e185b255ca06bc0d71ce239b473a40d781ae3f7c2638fd081af39b47ea40cd84f61d7a065c00f007a3f8205fcdaf0975024ea3a82ad226a4a1c23084ee80e31cac0b883a503d900f62ba86eb00e2045425a813f012607dc4e680bf0e461c6c36a89df1ff6114c2458fcb01b6039c01e80a5095638e205fc071096a172c00380d32c6a036c0708e011b8202341f78fb903c23a5c07c89d48127024c77785752726001c35a8071022a36ac7bf81d51bc9024e03881150dd612d4391871b13be1acc7fd8eef03a60724049803d827e01247f38fcb1c023a5c003844f007a0334077826722f5024e229818080e301c40498e790242049c77780bf1efe044c4e48e7903ce0e0caf440bf81263bbc7f0814900e239e40958121096a228ca17919127323c2c79880071fce00ec02580d30ec227340f391fc80e3024c3758e790256048436a871b1fc23bbc0a48071082a038406380db000e370470083ef1f72))))) (q (q (q (ReplayFast.packedGroup 6 0xf402780250762259c059405d85a644ba012c3a900720174a3087e107aa009429e803d076202ce5018c8713f9017602e804f007a14ea02ec0392b1e01741d88a092c82223c41e864f07620cba02ec039020a05d40bc816301661b540d483a90312017402780d70dae4abc08740d78072476448c86e7194212540d4803d249e129c0888a1d061e044c6c6874701ad044e5b9895f07f9044601e811102265b441fe4113986e30e4562824f1869044601e811114ba29844f6824f14bd04469d9883711224774b208a6e820b532401c40b38086013e01c804f029e1b9c1188759048e121c00a81a30b660824088404f875200e4059804f020a00e405982e502c204441ba95e4820b00e405982e505160ea4012859d009e0414ac18fcf06ea0ea44e2819a821f53244808c99115d04161d4837b046e043a059c039075204140b890e3040605841d481bd037610d4af280b329f6044c361808302ae06343ae82d5021f4e541f99520820b0ec4505803d076227f450190c513fd03561dd83c5267227e2033cb3301fa2d143ee8afc809f0b94af29247031e532201ec039076200f406a80670cae00e40be91950d861aec06a803d009e0ea428a84ff0a3a0ec489f888f1b16043c09385f11ace2d14850860d0cbe08ac082410fa27e223c41e80392ea2035401e83a90a2a05f427f851d07621d2c31690a1020a0d1469196f114f90356ab58038813b05f446e404f80720ea428a817d09fe147429e848307625d44145919529920bac01e809d01aa041432d862d0cea353c0278b4721ae2d045958b33040e1b8c57e40d589ea14f406a91b7168104165a4958f141102760be94c900cf2c7cac789fc807b00e40be919505d60b5cba883bb29920ea428a84ff0a3a14f424183b10e6e00f436f883111321da489f8b1713fa188486b8497023d00f6a648af515de08445784039820a050c1d6803900ce00f404e80ef0177321c0a6409d8766022c5e6948f179247744438ff72e1a1d02045c9d32c8100f60458039020a0eb401e80470f7e2f1a01ec08b007204140a183ad01de2f5c8e18499146202743af8be32c82223440e803d23d2244a01ec411095a13d429d803c813b523c4894047808e0afa045c3ad02861b54045837b06fa0dd401c809d00ce041408781250dd602ec0e188a9228a16140b092b31de502ee1ba8165026a0ecc2a780bb2c662d32092c143020a019c0458039075a1b541bd8375013a04940b281350766577c2a78bac826b2d3cb198bcc824b22a42c2816104060f74351410f86ea1c5c0e388a8813b1d7404e80f1002a28b41558719038e0944152408b8116080c087811102ca043c045820300ce00e40a183ad0752053432b913f0222434c44788870eba28b44078ff722ea04945e68bc903260b7a092c6570655043e045820302c1022e087808b00ce04140a183df07523dd41f98edf034e166c318906a82234ec4777410f820a022c033950081170414087859d07e6019c04583dd0b523b62087c067020a167404583dd1ee5022e0a183a9075a0b8c9189597044205346938a2a80cf041409b83e507ce00e40828143021e019c045853b1e71019e087810502860ea4088812503fe04d4030823700cd04d60a18105011504960a18105021e04441f283e901163b02088c3bb04fe5034066410f87ca0fa408281430406058475e808b86ea09fa01cc10502860ea401c83bb0e52022c087816702220dcc91881c90e2504461dd8d030ab2080c08b410f81161d7c1dd813704fe1dec42b408b826e073c13f4039875a050c08280390116523c5ee86530e5a223c407814d2b122ee2045c03902861b541d6808b029a195c8698a2d013b19d437486030eba068c24284270e39022e01c865b0e52050c36a83ad0752053432b90d3145a19d402086e90c06049c22a9729224200242c68c9f0c921c9421b8ba6807304140a186d5075200e4045818b0ebe00240928c9f092210b42ac909906e604d2045c7290daa04441bd837511f605cc1888d0d0d8255142444039820a050c0b4811106ea53340a18105075a05a408883750e520ec41d48e67032208bc7da813f0072043c185809d1a0e1ba47de8a2d089e094c394830b1a0e3ef418b8f051e56344c2ec826880733ed409f83750e5238c401c810b0f26022c18483191a0e1ba47de8a2d2092113c79585d906de09a67d880c708a618ea045ce3106ea0df436a83a920a63c1436182e722561c6c795938301165d0c304422f86ea0dec36a87190e0a336436883191c620b9c782912b21023caa0c8c143020a04441d4849d032216f476f80191de9064636081430daa1c6c1be83a90d6a3b7c20a8ef482231b541d48c9f092204447ba83f307e23b7c0038061119241ac20585bd289d044664f849104d606440b9827d296608bc85a86c9289e3dbc088903708c609a213ec72903aa373c13e851b19f60f6a13ec173037a0a7c319419187ba0b8c3bd819084d7327c248853902ce10b42ac83dd05c60646918923322e21034acb926a82d304140a183a903161d7c0048c9f092210b42ac859507be56147b9411987b20642082c169020a04640a1875702ab518426a815482d304140b483ad145d041608c8489075a05340828119075a09ac5e98bc684d704141d6827d04d6050c36a86e70eae2f4c38d885f0f3e2eea13ecbd3175d) (ReplayFast.packedGroup 6 0x3e22042c04b00923c7c1208e58802f000c1138017066206f405281c0802f12240018f41000e3e8434b868b23f62da4102853a801b0714af540038006089c0068331010900360068003000e089c37f875f002e38443aa401780063d0400b8226810b02141564017800e005c7d0400d80063d04003822700121d7429d8fa08007002c11383f50002000c72c8143027601241fa800101a600340a28156801b36d477f825f0019000e00583f5000236d46a880d30daa0bdc1138145027e3bfc0a180031c5203cc18587171f0a05240068d13009a3c7c7c18ca925dd000e06982f70282000c006413f844e002c1fa8001028a1b54184813f0286055e1fa83171c5205046da80d30019051613387151f15050e38a87171f16113c7c2413f9aa201340258f831e3e32a41a382152706179c686400d806e0bdc0cc8773249200343e08e2904460c5c77f400b9d563b7c11387151dba099c38b8ed70012369406880371da633b400282ad02863914024813f033230b4005808f011a1e8473e8dd3127e05140348be1100e3b6a0a2ced305ee0c5c12d8e14828738441568227000a1c2c00487170e2a1bfc676898d02860dd418c88fb1a1a488c24f80850baa062a0a1c227000a3aac76e82671b4a00dc769806904823a8c02581431c2a06dc0a28e0b033202346e9414382a233b43d241358b2e186a092c0250eba000409281ad02c104960928129026a142c2e581a2826b049409481350c26134209ac12904e6068a094c75d1efe001c1fb8eef0412082c2d98c92824b1d7400a871102be142438285d3090e16942c581df23fa51841f0412381aa294208fc657004a4c2c821411b804a0002089c6cf2c1d03260be80c881fb193c4ca8c8e80b30164b20888f107a193cabe89e880b3293402c80d5004a293c0b6850328c2291429e8a3a80b32934521849700b2010c27b80fd149e1b740c281e3104a132421281cd230210448a1804114920c9452540fd80b2010c52180d7111a20742818a49230628ca02cc059142203f4511811318fe293a089c05901fa04461ec801c81fb0164508802501fa2934b9f88871fee53940a78a4e80b301640888a4f183203f402c8111149e009452680d5022504461e9801c80b303f4526864f14460164527801d077627a4b7094af0f0a29244ff886d087a482a02cca2307820164522811b022227fa08dc0fd149a00940b3811394861b7498b405994461cdc08889ff06ea0ee402c80d50819044658580d5148503f60788a43146644fc24b888d103a03f40d184f52e3a12b44eb8a4881fb17c430697171491035606a80fd0642044401287370e62506c4438a1121723fdc64a83c513461b7c39e8a2313fe188cb8894f6822300941828a15148a1b7c3378111237d03f607e80250226046ca0d8a4a823703f406a850101e2047c08d8a4d0c02484cac8836513fe46744f44113804a03f436d8731110e3fdc089411f804a506a02cc0252836288c02c8a4a823703f408d80252836292208dc0fd235600943f695611465044eaf796c713d103f607e80d5127650ec93b812302ce420c0948501093a1ca4089811b0a7a1be425d85392e4a00c417695e919f20cd208dc0d50236059c2aa853924ee24ec2809083287631a208dc0d5004a1b2c69b80f114c1044e06a956301fb03544f680f101f9044632b8a3681fb19c40128a610592366206ac73701fa035c4438ff701aa259c087d70513d9035602180d5021e0bac2a1941707764912087c04301fa035c4438ff721721d8c4189736820b0edc00040fd81aa584402180d501ae221c7fb888d1b2e0e0439b80fd245204141e2936b106245a43a187e5149631e44ff4105910e3fdc4478819101e1cdc87a8a11141e43e433793412d16286c21291bb052503f60be80d481af009439840d581aa02b6056889881ab010c4668743144608f44f440ad804a5d72033d43b0df2238a029c6d3024e1c7c306875e809f0ed4000403d912622848084039803a010a012c0ad00a6013c01c83b10752019c0b18171004a0a2c06a803d103e40a406b8b1c807b0ec401e80ad007256cc033c06701fa0096056802503e903f603380ad007a0ec4501803900ce3ffc1dd80ad00a6013c1d8881f13fa035e06f8d0b167d019e0568025009e014c3af803d0072019c1d490e32236465403d80d703aa008a06bd00b1b9d01ee35d86eb1312494403092ad0c6201ec059c53b0605019e1d4803921c602b4012804f00a61d7c01e83b1223646541dd82d70d86019c32e823312e202cc4c482d5206e18c2059c3a91c8e4d0a033c0d700cd02b601c83a9009e0094029875f0166062439590e30dda0dd49239231246645c4056846308ba143414381790ddd02ce059803880a7014c08a803881670b9401295e480a70094027803d00720ec41d480b302e2438c978865b223646541dd86bb05ae04142dd860d22863fac208836b01fa043c58b8b1514f62bbc58887c5163626ac08d8d3f047e226c8428d9700a5043e01e83b1021e2cd48628b24821f00f41d886571a162bcc59188392116516a07ec3b1009e009401e803901fa2d0458f8a8716562bf4b3e865723be1504371823f0fbe210419c857e820b4a0c05580d7163e2cac32b913f216240aa06bc0d7162e2bd45ef8a8281af035c15a8af317be2a0206bcd0b16322bbc329817e8167)) (q (ReplayFast.packedGroup 6 0x471c52b8a730882125c3708429207a3e5416d843080ff009453b80d50e62295c44386dd1fee0cca03dc07b17aa2b7c600811f184901ee600913f111a01fc0d48b8d008632ac1ea8479189a2cfc24c807b190d01fe3af806c80f7484429e92e318b501b6012810480cb1564032405b80b63502034c06903e207bc97193c5036e4ebc3e883e280d31f84034801d008600cc38b802505962dd2034c01d255e089a032c17303e100e6280806480671f8400e806d006600e43f0928b00661f8401c8069004a0004566949b221e0ee41db8b3128122f0a034c03300721b9c00e82c9158e009403d80af00d22b1203dc039006627aa02dd2d304a100ce3f080390066007496c40338066485c29e87e1003a016c036d2af000d016e02d84f71f69016e1f783e723c100ce00e911700661f8462d864f1846485c6a584f9189500ce01980390dce1d3c32f863f0fc20074761805b00f63094187806d0bba2dac91988c3164901b6429909d0ed221bc8ee8735255619fc61083a9164a0b1c98e405b803a1f847618039242e14f42f8805b085201b418785f303422ffc409892a80db00743f0803900b617c490b807f092e01b203fc01d09ea19ac27c8c4c80db1b8490b853d0dce1f8400e81a10e36315c35d86d523ba58ec05c8b3f05b22e3202dc5f1184a0c3c2f981a1184100ce01c9117003a00cc187805b15ba2af4327806d00f7176c8ef885280db17c42f981a115b5016e01989270dce016c125803900660c3c88b8727157e01b453e86d52466077438f83a11a1a461c7d8406d8dc216bc32784972c29016e01c86e7003a016cac7962480b700cc32786e7242e09842b2850f00720c3c3a7863d0c7e1f8488b801d00b6147c1d1925b074e0ea435d962b0e6a0774036888d240e27cc90889e280b73f3443d90991b1900ce37392170fc2445c00e8adf15d22b0402d8ad700662b9433589bf0da6471202dc56513e900e63f092170ace570c02d8039145e14f432780592dd6289a01cd2170ace1f8401c89f5061a10e201cc0392b86485c2b38077921e27b201cd2170ace016c01c806300b23efc034c64f0e6a59cc4434063804a0ca201cd2170ace00e202dd2170ace1b9c3a7801d076e47cc92c805b19fe038c03f405b8dce1d3c31f83b7073e489c3f081a92b86007403d805b0a0e1b9c3a783b70c7e18bc47e92270352228c157405b8dce1d3c31f83b723e6489c3f081a9003a1c6c38f8fcd273100de95081f0802f1aec3618ccf0c61003637383d52299002e2d285bd01ca539c38b800f08be03940ae805504ea00640494003844e000c0058017006e01dc031808d07ce38fc70792b5036e01a402d800d0439016e00182270016016c03180850119003600182270016005c01b8063011a0f9c003871704b238fc70780eb00924ad403b893305ee06dc0e080690662003427b917a811b14f400080091d96565429d4063844e000c005807700c60234754826700021c54767408d844e000c005807700c6016c042c3e7000e1c547598e9b04ba45bc74f4077810a0f9c00387150e2e01dc759408580021c5438b8ecf00ef113c12c4063801600dc49980170006089c03183c500ee368c7548e431c263b34068804901d604e48bd800109821c5c764407792660f9c0038e3f1c1e4ad47588717001201240758259098205948bd853b069d018e01b8017001600944998da31d52390c70980d1009204e43f3405b801600dc49980170006089c19681b700b60f9c0038ce51c7e383c95a87150e2e002449f80eb1d660964227807700c63ac426080f527460d3c2ba853a80ef1c54759870b19ca0dd474d825d1d3e0cf483e8cf523f63844651925d080e1c92031c93300c601a6063947b0f8d018e71f8049256a1f9c707405b865a24cc6d18ea91c86384c068813900021c5438b8ecf04b2099c22793a3095612d42618ec523723b1a01bc00b044e00dc1ba86ed00c633ac02d800080c7089c001800b006e1bb41ba83e7000e339402dc70b04d900de15682750205005e01282270006002c75480011b4633ac4c6801725ca37440eb82ad036e054497440178016000c7548001044e1c547678ceb131a1c2c0a88d011976322c19f8ea1016a0aec76385ed0bb227ca005c00307de0fa40058001044e005c0a887151e9a0904787825d009636b406780371a5a018c38b825911964d4c0cf81db2d2d005e00183e907de00041138e510e2a3d34385813b00060fa41f78dad019e002c00b81fd0f6e1ed401b8d2d00c6000411385f10e2e096485593fb04aa097477b8f0f20fa08548fd8e110cba497465194f904321c9420186f70bd1005e1f4800107de089c00b87171e8d005e2ba83e900020fbc11384f504ae3d249dd8e830e2a3d34227813b0092033c01b808f002e1e0c02d8776802f1e843d68077077a44ca005c00307d20fbc6d680cf006e000411387150e2e00247a68259089e05240058e51002e15d429d8f48802f012417b81fd082e1ecc13187931dee042c18b8e228017000c1f48001044e1b5438b825902920fbc38a8f4d089e0dec1ba86ff1b5a033c69688fb1a1a12d400582571095002e1ba86ff0daa34340ed84df0135000e00582270006005c1fa80d31aa236d40008037010a001403487171f0a052437f871500121c2c7c587d904ce113c0cc808f011a3a1c6f78be11196) (q (ReplayFast.packedGroup 6 0xdcc3894085810a278402180252e7e223440e801d0772491c0839262810b00744f0877b13d50076012801d010a0ef416e817b0e620bec23d91b3111a221c0b187db0222143c0fd804313c2023e012902f21220a0c14286250c3e401443687fb0fbe0b741de8367204e0c04070927f22ba0fe406980ed04be05ac3d587af0f5a1ef43e68225059e023c1f692930eee012c19b411182f60e040fb8111008507de012808505f600740fb89e0818b113406241f7810a00741de90050ff60b748d980250e62221c81790910c3e18ac11c8575111a1f6c447880f05f6409c07081f7047655b44f3423b820e058c055853b037108e60128731111a1f6c447880f14060d9c81380e107f2034c076928f08ee28da0bdc085004a00741c082fb02f5021600e89f9010a287c58580d5142502161c08118803b009411c8731110e42e400e8a15010a284ca5d8058810b08e400e8a150932009411d8731110e42e41c08447010a010a00ec025047208ec3988887205e1b5400e8a1319a20b5c28989e2803b0074021802504721cc4446881d230210448f482932306283a00ec01d047708e450f823d13c508e601296db047208ec1de8025070208fc1dc83d90a763e1a11fc0250eb20ca211dc23b004a0ee4000900510da0b741de86d52366058c30886e702f20c3c09385f11e8a016211dc0252db608e617d89f682ab05e40aa423793d6279c6ba89ec846b03540b242338472063a07dc74300b1030e33d80fa806319ec061400d801a00c20aac155006104a60948030824b049401840a9815200c207cc0f90061045608a803080bb0174018422d845a00c2118c67b047504360868030839f073c018422f888a00c2114c27b0061089e33d865482b30564018418b8cf6062a111c277006107ae0f58030802b005401841a3834600c2072c0e50061087648d8030836319ec0d84219905200c207fc0ff0061085633d950e841f18b401840f181e200c2103d6bb006107fe687803083fb1a2401841f5a61200c20f8d31f006107be639803083bf3df401841dd8c9a00c20e8c1d10061076ea47803083af1344018416d82da00c20e9c5cd00610736150803080f301e40184097812e00c20e4c6f50061071e2d980308083010401841c5ae5200c20e1c50300610706b3580308357326c01841a9885e00c20d0d4c50061067ea308030833732b40184197a28600c20c9c7e1006102f605e80308323217c018418f86d600c20c6c229006106262ff8030830b183401841838cf61d7a0bfc603006105e63ab803082ef1d7401841758d3a00c20b4c69b0061059e34c803082bb1a3c01841578d1a00c20a8c6870061053e33b8030828b19d401841438cb600c20a0c659006104fe30a80308277184c01841398d4200c2097c487006104761688030803b007421183d8822f2b9c02b8ad88217532c0814109958e577c5684103821243a40b8802502064db488d83bb0e62223444388930fb63fdc3ff810b150e043454b410b821620c499e933b123a14f41c895e482172a443a18a8c82130094081875d0209040e88d83b70186040c3af811a820700c408183d10776120c0129451151e2a2c8628a8c8207030c1e883bb00622a5c012817129962a1cb9f902d076e22340fb811b0fb61d7c2ce967101c103ee07d80d5018627da07dc0c301f627da080c9f70a9a27aa07dc9eb0aa20162061d58f01860b1c01880250202016207bc2f1032d030e061817d076e5d4427f87470235030e07d810300620edc06189e713da590408d888f0e8e203c3f180f682070f5406141018cca366207dc031059200c433380f281eb1bec10740f3804a3662075c01d2c4d0196101806481cb0dd40bb40e38d8603ea01cc0f1007102660be809881b30ed40c440b9876e0e4a05ac10104e102be236812e814b0eac08e409b87760d6204ac1e306e221e44439202812705cc188407f8a26502435482c080d3159437995c107ae571403f90ff001218f40b982710a660d6c31f92e3012601a483281ab0f75024e97181ad036a03640f8408f892e4d52046c499110e42e4042c35700b100c695b803080ff1274b6b407b86ea1032018c07b006201fc0428025011a023c39788871fee024c29c90790972025436e90b32bde2b0204acc1507fa2f0c08f8acc81270094397888721d2024c01a8bb703a62b02049d0e9004a2f340e98ad6811f01ec046803100fe021432b86190c3e009439890e9110e2ea41e09106811b01fc0b280251816000432b808d076e2f8a046c02500022bb445b83b91691021610180850e5214e42ac817320f2551408b86b9092a1b041dd808d02ca0e5c32a408d804a1cc44438ff711a61b7485990eb0c422dbc16e87e4810b0214046808f012605945f195b904f2311a049c025283631fc5db408f96aa2e6c11e8a94811b0094042808d1736506c5b7408d804a02140468aed28362b02046c171010a080c1e1802529920edc8ca82d70d8602340b2818316920674119836702c2142c1bf8f6c811b1b7cb22408598aa2e140848bfa80ff00c40a7840f0eb2007404a84f50abe471cb61879100fe0214adc8bcd176e19ac516408596de2e5c3358b8480ff00945bd8bc305f62b32018c07f0eb200c411a8a56806301fc0188a61004a01649078a3e8063053c517801d07761d6401285390b46155cb03803100b2) (ReplayFast.packedGroup 6 0x150c2a48be515561dec3998b10821f053411e8ab0820f041c087854717cd043e07095df0dba1cfc44c8769029a085c083810f162a0814398410f896a08a44cb8be6820f0534337813281c3041c0a6810f231e038458b83cb16221d0c44c876922721cc2070c107029a043c8c780e100ca2c52070c107029a043c1e586df01c25912087c107029a2bbc58583fd021e2d7c078864f06ba2a2a087c08516b1041e0a687370772043c088802500fa076c1498653020d0446087814d0222193c0834111877200940bb8000821f31fc0a6410791ee2a2a082c5470a9a2d7c0328b5c8203093407440fd8b0a14ea07dc71f04461c82076c14f02f21b9c94e40eb84fe0f6c1df40d39fee32540c040d18c8a0a3414482c481830dd436a8949017f0dd4171822905c2077c91640298ab200a205ac367111a224c3ed87ff24fe0fe411082c7034101f60c1800080d7082c2d280d080cb00a42ac801c8053034c014402da846115c98840298052592400e4029897600a429c802d003a05cc0f693c5018206f40dc807d077202fa016c01d0a7201ac0758029005a054c9508131016a05cc0328533257a0d4c323821f088603b4b2540eb803a01ac2d580292542019400e81d90a66191c29886cf00d600b495e875901d60d4c10f8443210603b618e82e081d713141ed40e9840e0072070c14d05b647ba06cc19f0aca007206ac3d7003901be0b9801c800b06dc002806e81a7080c00e40d18412071c0d140a381464a82006c03100190316a65801c818710d4a7d40bbab1e007204cc10b003902360b2800080ef0a2ca75801c80b305cc29d404f81a2034c6d4404b809601247274033829a243c55540278312482a00ec01d004e00cc02c804f1449016603b804380b20272019c02700b200cc0928043004a296439884f7111a20748c08411032e29c4b8e8a40804f01dc02c801d01aa28c40139611143d009e02c80d513ee0094019873111261ffc44687db004e282c00e8a310786043203bc0590066049402180770066049402180d7110e3fdc02c80d523825c144f59003021d01660198125008600740bc819f038614f40468a2b013200943f688910ed600cc0a7801d2b7a0162046c025006605e4082407b804a2034bae87de806701ec0198031042a009400083b7006501ee012807b011a0f1c63686dd01d90236045807b804e0354046807b01761b74500407b8c9e00949559317111e1b7441e807a8177198c3278025237e023601983c7018500ce013801d13f64aac447883d0c9e55f400e824a804f0094013975d10d9009e00e80270066023433382c92cc20532046c01d004e092a019c01d004e00cc518804f01aa2892027c0d7110e3fdc00e86dd06bd00ce013812502a9009e0198025076a00040b28235009e009c39580d90436023452886dd262e0eec9878304811b00941da8001009e00cc0b282350e62198c327888f110e20f47fb86bd00f755f44f5404f824a00ce01281150062060c02740278f1a01ec04680330dd6009c143408d806602ec08c808c817700cc03d877b0a75023600e80d5146101ee0198025046a0ca2019c025006601ec0468099076a00042d081608133007405d8a26811b14ec03dc0330a72010c03d80e9299101ee06b88910ed6007402cd01f144900ce012853d006606b40ca81a70002016400486c880b300cc01281ad0002168429d40338a7a00941dc800100661d64021853b003a0264512814d01ae13dc446971d103a28acada9180806714f400e8033013214e4512876f146100ce0b091c0803b016400e8033004a08d40b2823d039627aa02cc01d00b200cc03d802501de0f0411a8a510dba4c5c092401d80b2010c03d801d00ef298c04680d6803b00cc02c807b003a038406a80cc80b301ec02c807702f200ca02cc02500661d64021808d0e6100ce062801d00f600cc07583bb004a00041dc86f300b203ec4f08a01121e0494021828113f903ee03d80c5003a1bcc0128001077200cc07583bb00b20b6c39989eb093603ecb9f888d110e54d485c893d223a279a07dc025024a08dc0214059940627b4a5786530c9e29740a781d28067009400083b9018a01ec01983bb01fa03140128033077603ec021805906c21504a4d910f071a187cb7540fd94061ccc4f640fb84620702062c07b01f6031409286632d961b7409180c501f6009409283c11a6e08f406a8100818b009400083b9018903ee03d806301c2031650582db004a0312070c04307824d645018967042d03163988887205e24ba03dc07b01c24aac443902f281203144fb8b0b01db03544f540c580f603849558887205e502444687db22ba224c3ff888f107a203c32782db004a22ac07691b522b2058c312862b03f6010c18089e70c9e5984115847308ee0b3406240eda556221c8179409111a1f6c447883d0c9e0b6c01280592a2254dc1f585f12cc608844f380fd082244ec2e889f081c301ec00e80e101da0eec0c940ed845e010c61488410e6601645e0816d13d5038607081250085038603d8381026e30a444c80fb051d02161e08549042d01ee00e807b010a03844f08059023e27f2070c77b04510216092807b810a0094b9f88871fee243c4f0801d070200943bd83b901c200041dd875902ca01ec85290cf0b710216012973f111e20f4327957d01090386394877b0772)))) (q (q (ReplayFast.packedGroup 6 0x2fa02dc01100b6313c0088c270fe62b84012909705fe31645c781970256019a02dc23d15a20094a0d8abc8097004400e809d000a2f5caee8bc70ce2009400896b72836092201cc01f0072012c00288cf1779012e00f8039047a0422022c1db04520a4a01cc011187e00145eb95b9171e08a45a08ae12bba1cca008c01f02f200440c8801c806b195c9104033816a007200cc717001700cc00f818d0e221c140af800b0e32117c25880190a1a001c2ba81a906ee0dec13782751fce3f2c7778d0d199e012c70e844d10a20e22008c011032500ce382801f02be116c286822d2b450046008801f01d22e9a008c01f033e00740f080ed02f200cc36a86e701d2036407f88df010203f49cf80108067007c0cf80e901b215ac0f481e702f203540a7803300b600d401c870f01fa172c87b4039803e03a406a8039174e07aa01cc01f01d2056a01acba702b61c8a019c01f0286008e0bf804108a60712002c01f076e01dc00280e902ee01ac09a8115003a05c4af2808b0375001605d8077076e007c00e911b2bca1b3c01a8023000a05640f38033135e00e407e826480731b3c36186bb051610d41db872b016203dc1a68409032e083c07d80a9063651d2002c01f00ee0074af280350046446ca65817105160edc02e80390bf600149e281ed233e0be413a821880731b3c01c8219006655e40c280f480731b0c35d828b076e01740a1872b02ea055c08e80a12af21abc0384023876e446c0ea80dd004500d603b801d2bca446ca6583b7006a07540118aad00c100d600f801d02e2050c03b95e50d86532c0e89283278a038c0c786cf0d760a2c395803503da056401986310e3626bc2fd831b1ff207f410c403585160edc02e89bd03ba00ce29d8032805304ec28481a2803f007c00e40218da6595a00fc021004a5cfc4438ff7008a539401c94cb111e20f44078665003e00a4327803500ca080c03e818b011a034c16f83cf22ea4424149862b2b620032046c3b9004a0dd4006838b2ccd01f6031803880cb009401c801f00c9011601c801f042a018a01cc029003e00e40778021042a01f432796eb0a7a0094101822709ea00340d8804480fb0094327807d076e0234b6e8ae0811b193c35682b917ad00e6012973f110e3fdc447883d004200a432794e5007202d4b7a957d151d00e6012973f110e40bc7fb888f107a199432780b5237e34dc86987432dea1aa436c853d01ae0e0447b808d01862b449ab8163040600e4280886902564dfc35c86c70d9e51e40dc826d016d035e327957d0139034e012973f110e3fdca7280d3145a22945c140d3804a5cfc4438ff70c9e43e4869854f073900c69c388f715890086014801f004203bc55d82c90061030e56a9173145902d6070834a811b0f041c7402180425604085403382e20edc21a94cb29f606ea010c01f00422b0c00f8021121e2ee2018c66301e5008633180251b32003423480250c9e1cd444390b906963fdc85286a70a2e058c06980df0a7a198c63380310406007c1648ab9151a1fe4095802128f100c600f80250c9e060c03e8031011a1cd4447883d013a00cc164938d0772001c2f8829d016a0d2c61840b580ae266c5ee408d8062007c046409d8216092a046c02500fa0edc5d84069968e22dc5754031803e009403e83b9003e00c45929359165500c600f80252e7e0b6c443902f0a262b0c9ac8abc803f009401880692572007c1268b2517625cfc16d8887205e144c55e401fa57201a40188029004a007c0468887205e040459a8bc705b6144c568408da556093459a401fac82223c006883d1032203c23586652572193cb54865128c611dc2f8841111da040424084252b522b7400f91cb15b501a61dc811b0eb24b02032c3b900f900f67408e92805300a49604033806215d40c1806c801b01a40328033029a0edc006803d011a2c7c0348033029a009403e873105160274ba8958b077602d45b2408d80660534ab5806980d2009401e808d00660edc0a64069801a00f40348c028067003401e803316ca56e40614033807a00340198ab7121e0e0434a80c3096a1ccc1148b1e8187030c06b8887205e0ff4019801d070200f400680250d2a2adcaa7873302c62c7c188853a81870ff400e803d001a00cc601907900d32ff40128731110e42e43e740338066003401e841280670074006803d00522ff401280f107fa2fac89b94ba801b009401980e901b21cc444390b90326003400e83d716b22d74ac38b5e801b00cc0bc8193033e00341fe8567003900361dd8025120a0534006801c8067007401880330062053401286650186143c014888501e6223444382c90fb640bc5588069124e2a2c1fe83bd2a923c3423d808f14f5030e018814d2c82221c85c8101121e2ac4ac38aae807b0074056803c81171b0c061819c807b00f408783d10776022c085810721aa04141fe80f10fe1043e88d803c820f00f491b810a8117007401e808b01c30f1c085408b8116007429e803d020e03841db8186820f00f42a7963321d22d62070c03d004a51448748b5c807b007401e80e1029a1cdc101810707fa04ac2ae80f128f2198c32790fd00420eec3fc8163004a5bccb8f4107807a00a40a695df047a2aba01ec14d078200f204ac6dd092e151c04a403d820e0534012803d221e5b24b834107820e0ff4070814d021e) (q (ReplayFast.packedGroup 6 0x7c0018025004e1cc4446881d001e01cc8c08411032e001c149400f803e009439888930ffe22343ed8003001e00440b881030786006c08680968037007c1e18025004e1cc4446881d092e46043728411032e006c16b91948037007c6cb88792c7602fc00d9513031d004600f8025004e1cc444687db103a221c05b80112b72125c8c0806b172210440cb80668023007c8178025004e025c056927f077a11ec8d994090442023c03c805700c9003e0128003001e031405682fb0131003eadc80c5003e009c0128731111a20748c08411032e019c003d1830019000e01e800301aa0094003800ba842009a003c025011a022417d808a8007007c00086eb0a1e002400e81730d8a5d4c00686350c8e00f400181971a66014a001c025219a221c817888d0fb6009c001808d011201c402887f508f6023c8fc4003804a433444987ff111a1f6c447880f0cae40ac055968b00ce0a4c052801a8003018c006801f000600dc00e8563000201b4025805b028608140f483510a7a009c003801f00c1001e86688871fee223440e83bb001e001c005802f230602a2005c01f0be2433444987ff111e203c32b83bb22ae306c8db846728b640ac06781f909ea112c391836506820fe410680a703320244aa140078cae01d4061930b0022211404c4001804a007c0008003006e00742b1853d0e52009c005851d0366003432b8023030a04fc0bf813b25864cb46bd963502a24e4c0ff8ba728ca22241c280c70532001c834814706a238840a48deb25c1008e01b8003003a158c5d3801f0e4600dc005800d219a223c40786570e52000c28e8001036a06b40a1801d0ac614f4013815b11120e14aaf821d0dda0524adb871b0d76008c00380bd03e2013c43d89371f8208341b1812d25c207947104023803e0a540cd400b803e050c0008003006e00742b1853d004e3ee40058931001a119431e846d0cae433401181f5111e1104adb880f1fb23f2c0268077039a3f9c5d382a3053a3f846e08f0b1112052401f4077801a195cb1a939301b611dc00392e51c01002e00f8003006e00742b1872909461294293800b0e4a07fa01bc027004a000401b801d0a76032a034c09d0039002e597800b1edd016e00f86ed0da6061402d821c80bb007c1dc80d100b9017e0198c308087007c0b4403d800a010c05c9752806f01dc0014017803e0b8c1ba922d01e203441dc805d20ca1abc060401388ea223a007c741246e19a2001c003004e017c0078017003a007c009812b024200dc06c81712996056c391886702fe21d429d40378dd6020404391a1013d005e02f801d002e05c401e947107a200da01ec017000a007400b94cb02e2017c00780030a1e061c0ad81b50366513c39194b32726028c3e3803d004d01661e083bd00a215140394017803e000c00e8059016a05cc013805f001e02cc06c80e500d2005c09d813f2c6a4e7c06380db03da467c841803d8876001c01e92bf1c35016600f800f004e017c06c80e5003a000c03480172c6a036c09f8059233e3bc200bc1cd002d01a602f800f003e039400e8003031a039c0b3815d0142172c245872300b20bd2008c01100d1036600880ea81af004408b40538022014a066c0110199035600880ee81a700441ce40478022011a03ac01100e9015e00880568137004404d40c3802205ba05fc01126e102ee008827e816f00447e340b580221662059c011227902c60088570815b00445e240a98022305a04cc011159d025e0088b32811b00445b8408b80222b0a044c011177101f600883dc80ef00442b4407380222df2038c011165501ae0088b0e80cf00445ee40658022310a017c0111855006e0088b44802f2cbca59853a801f006c02f801d003e06340b98ba72ea614140078311093a025c3808719002e00ba02fc003035a046a00dc53b0005004e00d86b303de26d2001c01d0022007c013806500ce4e7c245820101ce27345d3805f04ca02cc00983db0005019e008801f0276114c22f8b2f206a0aca032d079258a1ae43608027174e02244e6404b80220f6a022c073040900e624a9717227e17c444691e32621009e01c801f008a009c00e8065028a012c008801f00720114013801d00ca57740338bd7001a047c61340678ce200940a1823d001a195c8df814502e61b7c36e8b51177a05fcb0681c90ade1c240e240658022009462e806503e628b2032c01118ba0f1c338802500ca1cf444d88a10fb61ffcb6990e9167a04345c540658022317436f89ad1715009e00e8011003e00e40228add01325774125806515062b841dc8027039e2b6c6788a9080cb0044570918f042e2c2c548853d158e12740e4817f26ee05cc2b7960d29661c2404b4045803a00440228ae10db6007c085809d2bba525cb2390cf15b611240ed8a82808b004401c801f008a00740b990b5001a18f403283bb2ea25772032c04b0022195c2d78025219a434c4438bd72c62309a022c01d002200e400f80652bba01140338bd7187e2d0416d94092b4e1fba033c6db0cda02b439e404580ca0094033964700d65b6c022406b83b62f42033c01100ca2f5c61f8c270eda08a45c74065802205cc012960f1ffe0b5c1dd800d0cae1cbc869888d2b4e30fa030c041017a114c4e381d680b7006438e404b8172083a01cc04b0072007c02d801c80271b541ba91710026) (ReplayFast.packedGroup 5 0x1bc0118197006a002c00780210162436c1028731110e3fdc817802d179602545d982db164d00b6b838bbe8043007c013800300de00040118197005600d4005800f0e5209c427f8021040a3e7439884f7110e5c245df402b803e0004004806f0046065c006800f0006009c01684ff040a00bc01580358a92151c608402f883200e2016c01f00de008c0cb800d001e14f428d8387008a3e3c20c802b803e128c00780010012000c01680410e62221c7fb90f9145a31045858b4280470004004800b0dda008c015805308b6271c286402bab464cb4abc40238e52116409e40178e5209c4015842100222702005c00d003e00bc00b84a300020024001802d00460104005402f8226005e00f8037006a005c0a08003048a00ba005c00b21ca307201bc01f006a005c0cb8003001a50ec0208b79003a042c87295d6806b000c013803507020f1c0344035842608440064017803e1ca4000801702fe04ec67c80350176007c1dd872902fa0e44064932d0a3a088c14880f7087e02ba01ac01f00021ca400b8cf9000605fc5bc803702fa0e44006853d006900de00f8003002e05fc017cb79001a002c01a40178006005c0068023005e44fc4438ff7006e30443218b66806f4934013402f804e43943a140238006009c108821280431bf438486d0802f007c0008009000605f4006960f07220bc4abc853d25a6007408590810ce2063c8728d56801f007c08a801f00021ca40108cfb004e003c00686d5001205a409c95b7174e049cabc86e90016005c20c802302e612a4110803b064e4c841218f09275e06940d7834f0a6a3f247e18e8f1cd2052c7f683c909ee012441f4023a10e01f40588faa8043007c000800902d22e9c9884017804e000c00b84f7003708446084017a36e009a008c01f030a065c251952f2621003e00f81da8017000c01385490a8e2eb460980591fd1000e0008003001e0334005800f004a1cc4448876b111a207400186ed002e0044013800d1782460c01740118006003c0058097002258440564011804a1cc4443902f0021005e00f8001001200940138731110e40bc446881d032e1b4c07c841109ea46042568097092a31f40568011a8120262005c00f0006035400280250016009c3988887205e2234412881d065a02a404480b324c601fc045400f803a007c01e8011001e03540008003004a1cc4446881d0086126400b80570016221c81787db0036065c03c8411044212b427a802106ca598c044401ba1d2019ca0480d6802f1b541ba9591154a13d4aa892348023007c012800f01aa002c0018143003a005c038400f8002000c00e8007ac1a05cc0df4003803a))) (q (ReplayFast.packedGroup 4 0x152003c01d000200143758003004e003c0128011000e158c00696db0cae43348b9888f1032002c5464011801e0094001802707824d640088b232d921d0a008c003004e003c0429359047a2aea007c003004e0094007805f008e2ebc337975d113200cc3a0400f803e009400e8001000a1bac0018027000e158c00690cd111e221c40c8ff700162c045a6807b0466253a005c5490cde0db49a084f5084a4d22004c00300be009a002c00d0006009c01290cd110e3fdc0028547006643aa002c003004e017c004800d004a43344438ff70cae000c00580050061002eb828ac480130004004800b001a003c00180270a8e1b7432b80952442078c16b83bb104a258c9b3400f800200240018027001e004489f802f110e3fdc01085491821003e00f800f00de000400586ed00121ca400180130282065c03c86d300a606ac6a3801718fa34cc22d853d05320d54a35865f02a6026c87287408027000c013801300350086b828ac88027004c00783a900064774443801d1fee40bcb8397050139004e013800b000614f400e90af2e4208f4161400f80de00340158021001e14f429b86350c8e004c8ee400f801a0084013800f09ee460c40e88430af1003e005806f001a008420c800f0006007486d820523ba0da444397091759008600f80270006) (q (ReplayFast.packedGroup 2 0x4a2002c01f0002068c09781c68007000428580830006000400f80150346172c0944003803e000401485df02c10006002803d003a002c00280070126000400180270012009439888871fee1d0c1ca400b800a001c04980010006009c02f80d28003001c36a800500020dd40218949154a141c282805d0f52) (ReplayFast.packedGroup 0 0xf800101e2000400f80030052001400c859703ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37022 : (runProg 6 (evenMask 217) (s37022,get4 s37022 0) p37022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h62 h64 h78 h86 h87 h96 h102 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37022 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z786 78),(R Z4943 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u1 Z1663 1),(R Z5689 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2694 124),(R (R Z7033 u46 46) u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R Z5200 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2000 u40 40),Z6010,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7306 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4238 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R Z5329 u103 103),Z1305,Z1305⟩,⟨(R u124 Z2274 124),Z6358,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3086 124),(R Z7527 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z638,(R Z4477 u102 102),Z638,Z638⟩,⟨Z1447,Z5482,Z1447,Z1447⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6652 u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3375,(R Z7731 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4967 u15 15) u102 102),Z864,Z864⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5732 u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2726 53),(R Z7106 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1115 86),(R Z5228 u87 87),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2125 121),(R Z6098 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2905 104),Z7413,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z526,Z4288,Z526,Z526⟩,⟨Z1335,(R Z5364 u103 103),Z1335,Z1335⟩,⟨Z2326,Z6430,Z2326,Z2326⟩,⟨(R u124 Z3102 124),(R Z7593 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4524 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1496,(R Z5524 u102 102),Z1496,Z1496⟩,⟨Z2496,Z6781,Z2496,Z2496⟩,⟨Z3427,(R Z7763 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3759,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z938,(R (R Z5001 u15 15) u102 102),Z938,Z938⟩,⟨(R Z1817 u103 103),Z5802,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2747 117),Z7191,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4088 u15 15),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1143,(R (R Z5264 u87 87) u103 103),Z1143,Z1143⟩,⟨Z2196,(R Z6168 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2937 121),(R Z7443 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4342,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,Z5402,Z1372,Z1372⟩,⟨Z2403,Z6498,Z2403,Z2403⟩,⟨(R (R Z3235 u61 61) u64 64),Z7643,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4645,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1557 32),Z5554,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2576,(R (R Z6880 u46 46) u64 64),Z2576,Z2576⟩,⟨Z3495,(R Z7802 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3801,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z5032 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5856,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2807 53),Z7254,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4197 u87 87),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u57 Z1251 57),(R Z5297 u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,Z6298,Z2230,Z2230⟩,⟨(R u57 Z3013 57),Z7463,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,Z4388,Z595,Z595⟩,⟨Z1392,(R Z5448 u102 102),Z1392,Z1392⟩,⟨Z2439,Z6582,Z2439,Z2439⟩,⟨Z3317,(R Z7682 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z747,(R (R Z4921 u15 15) u87 87),Z747,Z747⟩,⟨(R (R Z1604 u87 87) u96 96),Z5580,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2646,(R Z6970 u64 64),Z2646,Z2646⟩,⟨Z3575,(R (R Z7845 u46 46) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z797 78),(R Z4948 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1698 65),(R Z5701 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2700 124),Z7042,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3874,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5208 u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u104 (R (R Z2077 u102 102) u103 103) 104),(R Z6028 u64 64),(R u104 (R (R Z2077 u102 102) u103 103) 104),(R u104 (R (R Z2077 u102 102) u103 103) 104)⟩,⟨Z2892,(R Z7358 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u42 Z456 42),(R Z4251 u87 87),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1316,Z5334,Z1316,Z1316⟩,⟨(R u124 Z2285 124),Z6374,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3090 124),(R Z7562 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z644,(R Z4488 u102 102),Z644,Z644⟩,⟨Z1461,Z5488,Z1461,Z1461⟩,⟨Z2484,(R Z6686 u64 64),Z2484,Z2484⟩,⟨Z3384,Z7738,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z890 u22 22),(R Z4972 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1782,(R Z5738 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7128,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,(R (R Z4054 u15 15) u87 87),Z225,Z225⟩,⟨(R u86 Z1119 86),(R Z5234 u87 87),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u42 Z2145 42),Z6114,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2922 57),Z7424,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z535,Z4296,Z535,Z535⟩,⟨Z1339,(R Z5369 u103 103),Z1339,Z1339⟩,⟨Z2334,Z6450,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7602,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4550 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1500,(R Z5528 u102 102),Z1500,Z1500⟩,⟨(R u104 Z2500 104),(R Z6792 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3443,(R Z7772 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z958,(R (R Z5006 u15 15) u103 103),Z958,Z958⟩,⟨(R u4 Z1828 4),Z5817,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),(R Z7198 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4098 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R Z5279 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2210,Z6186,Z2210,Z2210⟩,⟨(R u121 Z2941 121),Z7448,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4352,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1376,Z5414,Z1376,Z1376⟩,⟨Z2409,Z6526,Z2409,Z2409⟩,⟨Z3256,(R Z7648 u46 46),Z3256,Z3256⟩⟩,⟨⟨Z735,Z4658,Z735,Z735⟩,⟨Z1564,Z5560,Z1564,Z1564⟩,⟨Z2601,Z6910,Z2601,Z2601⟩,⟨Z3505,(R Z7813 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z5038 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),Z5958,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R Z7268 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,(R (R Z4210 u87 87) u103 103),Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z5303 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z6310,Z2236,Z2236⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7482 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4396,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),(R Z5456 u103 103),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2448 u103 103),Z6602,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3331,(R Z7687 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z751,(R (R (R Z4926 u15 15) u87 87) u103 103),Z751,Z751⟩,⟨(R u32 Z1609 32),(R (R Z5659 u102 102) u103 103),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2660,(R Z6981 u64 64),Z2660,Z2660⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z4955 u15 15) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5719 u103 103),Z1712,Z1712⟩,⟨(R u124 Z2707 124),Z7071,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3878,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),(R Z5215 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6050,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z2896,Z7378,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z478 78),Z4258,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1322,(R (R Z5352 u102 102) u103 103),Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6398 u64 64),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u124 Z3094 124),(R Z7574 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4497 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1471 u61 61),Z5494,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u104 Z2488 104),(R (R Z6698 u46 46) u64 64),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3412,(R Z7747 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z901 86),(R Z4978 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1790,(R Z5749 u103 103),Z1790,Z1790⟩,⟨(R u117 Z2738 117),(R Z7144 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4064 u15 15),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1125 86),(R (R Z5251 u87 87) u102 102),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6130,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7431,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z543,Z4313,Z543,Z543⟩,⟨Z1346,Z5386,Z1346,Z1346⟩,⟨Z2344,Z6466,Z2344,Z2344⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7629 u46 46) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4592,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5535 u103 103),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,(R Z7781 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z968 u87 87),(R Z5021 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1848 68),Z5827,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7228,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4106 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1221 86),(R Z5285 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2217,Z6214,Z2217,Z2217⟩,⟨(R u121 Z2945 121),(R Z7452 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4367,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1381,Z5424,Z1381,Z1381⟩,⟨Z2418,Z6536,Z2418,Z2418⟩,⟨Z3260,(R Z7656 u46 46),Z3260,Z3260⟩⟩,⟨⟨Z739,Z4676,Z739,Z739⟩,⟨Z1591,Z5566,Z1591,Z1591⟩,⟨Z2609,Z6936,Z2609,Z2609⟩,⟨Z3540,(R Z7823 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R Z5046 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5974,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2821 53),(R Z7283 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4221 u87 87),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R Z5316 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z6322,Z2240,Z2240⟩,⟨(R u121 Z3037 121),(R Z7487 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4404,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1422,(R Z5463 u103 103),Z1422,Z1422⟩,⟨(R Z2452 u103 103),Z6622,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3351,(R Z7696 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z755,(R (R Z4931 u15 15) u87 87),Z755,Z755⟩,⟨(R u32 Z1617 32),(R Z5675 u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2666,(R Z6997 u46 46),Z2666,Z2666⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4960 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1729 42),(R Z5725 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2721 53),(R Z7078 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1107 86),(R (R Z5223 u87 87) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6074,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u104 Z2901 104),(R Z7396 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z515 u15 15),Z4277,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1329,(R Z5357 u102 102),Z1329,Z1329⟩,⟨(R Z2321 u61 61),Z6410,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u124 Z3098 124),Z7579,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4512 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1479,Z5502,Z1479,Z1479⟩,⟨Z2492,Z6716,Z2492,Z2492⟩,⟨Z3418,(R Z7753 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R (R Z4995 u15 15) u102 102),Z917,Z917⟩,⟨(R Z1813 u103 103),Z5792,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2742 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4076 u15 15) u102 102),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1132,(R (R Z5259 u87 87) u103 103),Z1132,Z1132⟩,⟨Z2191,(R Z6154 u46 46),Z2191,Z2191⟩,⟨(R u121 Z2933 121),Z7435,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4322 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,Z5393,Z1363,Z1363⟩,⟨(R u78 Z2378 78),(R Z6489 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3230,(R Z7639 u46 46),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z700 78),Z4624,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5541 u103 103),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,(R (R Z7793 u46 46) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3792,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z976 4),(R Z5028 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5842,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2780 117),Z7248,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4190 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R Z5291 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,(R Z6230 u64 64),Z2222,Z2222⟩,⟨Z2999,(R Z7457 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z587 68),(R Z4376 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1388,(R (R Z5443 u102 102) u103 103),Z1388,Z1388⟩,⟨Z2431,Z6562,Z2431,Z2431⟩,⟨(R u124 Z3296 124),(R Z7666 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z743,Z4706,Z743,Z743⟩,⟨(R (R Z1600 u87 87) u96 96),Z5572,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2623,(R Z6958 u64 64),Z2623,Z2623⟩,⟨Z3564,(R (R Z7829 u46 46) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R Z5194 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),Z5990,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4228 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,Z5322,Z1296,Z1296⟩,⟨Z2247,(R Z6346 u64 64),Z2247,Z2247⟩,⟨(R u121 Z3041 121),(R Z7508 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4417,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 Z1430 124),Z5476,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6638 u46 46),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3357,(R Z7717 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u32 Z777 32),(R Z4937 u15 15),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5681 u102 102),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2690 u60 60),(R Z7008 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u78 Z788 78),(R Z4944 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1689 65),(R Z5692 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2697 124),(R Z7035 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3866,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),(R Z5201 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2001 u40 40),(R Z6014 u46 46),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7333,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4239 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1310 u58 58),Z5331,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2275,Z6362,Z2275,Z2275⟩,⟨(R u124 Z3087 124),(R Z7530 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z639,(R Z4480 u102 102),Z639,Z639⟩,⟨Z1450,Z5483,Z1450,Z1450⟩,⟨Z2481,(R Z6674 u46 46),Z2481,Z2481⟩,⟨Z3376,Z7734,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u22 22),(R (R Z4968 u15 15) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5733 u103 103),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2728 53),Z7108,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3910,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1116 86),(R Z5229 u87 87),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2126 121),(R Z6100 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2907,Z7414,Z2907,Z2907⟩⟩,⟨⟨Z529,Z4290,Z529,Z529⟩,⟨Z1336,(R Z5365 u103 103),Z1336,Z1336⟩,⟨Z2328,Z6442,Z2328,Z2328⟩,⟨(R u124 Z3103 124),(R Z7596 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4528 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1497,(R Z5525 u102 102),Z1497,Z1497⟩,⟨(R u104 Z2497 104),Z6783,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3428,(R (R Z7765 u46 46) u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3760,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,(R (R Z5003 u15 15) u103 103),Z940,Z940⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨(R u117 Z2748 117),Z7192,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z4090 u15 15),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨Z1146,(R (R Z5267 u87 87) u103 103),Z1146,Z1146⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z7444,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4344,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,Z5403,Z1373,Z1373⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,⟨(R Z3237 u61 61),Z7644,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z732,Z4648,Z732,Z732⟩,⟨(R u32 Z1558 32),Z5555,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2581 u58 58),(R Z6882 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3498,(R Z7808 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3803,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),(R Z5035 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z5859,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),(R Z7256 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4198 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1265 121),(R Z5298 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z6302,Z2233,Z2233⟩,⟨(R u57 Z3014 57),(R Z7464 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z599,Z4389,Z599,Z599⟩,⟨Z1393,(R Z5450 u102 102),Z1393,Z1393⟩,⟨Z2440,Z6594,Z2440,Z2440⟩,⟨Z3321,(R Z7683 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z748,(R (R Z4922 u15 15) u87 87),Z748,Z748⟩,⟨(R Z1605 u87 87),Z5583,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2648,Z6972,Z2648,Z2648⟩,⟨Z3577,(R Z7847 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z799 78),(R Z4951 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1700 65),(R Z5704 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2701 124),Z7048,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5210 u87 87) u102 102),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u104 (R (R Z2078 u102 102) u103 103) 104),Z6034,(R u104 (R (R Z2078 u102 102) u103 103) 104),(R u104 (R (R Z2078 u102 102) u103 103) 104)⟩,⟨(R u104 Z2893 104),(R Z7361 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4252 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,Z5335,Z1317,Z1317⟩,⟨(R u124 Z2287 124),Z6382,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3091 124),(R (R Z7563 u46 46) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z645,(R Z4489 u102 102),Z645,Z645⟩,⟨Z1464,Z5489,Z1464,Z1464⟩,⟨(R u104 Z2485 104),(R Z6688 u64 64),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3385,Z7739,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z895 86),(R Z4973 u15 15),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1787,(R Z5742 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R Z7133 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,(R (R Z4055 u15 15) u87 87),Z228,Z228⟩,⟨(R u86 Z1120 86),(R (R (R Z5247 u87 87) u102 102) u103 103),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u42 Z2151 42),Z6118,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2926 57),Z7425,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z538,Z4298,Z538,Z538⟩,⟨Z1340,(R Z5372 u103 103),Z1340,Z1340⟩,⟨Z2336,Z6454,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4552 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1501 32),(R Z5531 u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2503,(R Z6805 u64 64),Z2503,Z2503⟩,⟨Z3445,Z7773,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z5007 u15 15) u103 103),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1833 4),Z5818,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z7201 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R Z4100 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),(R Z5280 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2212,Z6194,Z2212,Z2212⟩,⟨(R u121 Z2942 121),(R Z7449 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4354,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1377,(R Z5419 u102 102),Z1377,Z1377⟩,⟨Z2412,(R Z6530 u64 64),Z2412,Z2412⟩,⟨Z3257,Z7649,Z3257,Z3257⟩⟩,⟨⟨Z736,Z4660,Z736,Z736⟩,⟨Z1566,Z5561,Z1566,Z1566⟩,⟨Z2602,(R Z6916 u64 64),Z2602,Z2602⟩,⟨Z3506,(R (R Z7814 u46 46) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3826,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z999 68),(R Z5041 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),Z5962,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7273,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4212 u87 87) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5306 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z6312,Z2237,Z2237⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7483 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4398,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1405 32),(R Z5457 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2449 u103 103),Z6610,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3337,Z7688,Z3337,Z3337⟩⟩,⟨⟨Z752,(R (R Z4928 u15 15) u87 87),Z752,Z752⟩,⟨(R u32 Z1611 32),(R (R Z5662 u102 102) u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,(R Z6988 u46 46),Z2661,Z2661⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3680,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R Z4957 u15 15),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u42 Z1717 42),(R Z5720 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u124 Z2709 124),Z7072,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3879,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1103 86),(R Z5216 u87 87),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6054,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z7391 u64 64),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z490 u106 106),Z4260,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,(R Z5354 u102 102),Z1325,Z1325⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6400 u64 64),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u124 Z3095 124),Z7575,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4498 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1472 u61 61),Z5495,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u104 Z2489 104),(R (R Z6700 u46 46) u64 64),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3413,Z7749,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z903 86),(R (R (R Z4991 u15 15) u102 102) u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1793,Z5789,Z1793,Z1793⟩,⟨(R u117 Z2739 117),(R Z7148 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4066 u15 15),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1126 86),(R (R Z5253 u87 87) u102 102),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6134,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2930 121),Z7432,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z544,Z4314,Z544,Z544⟩,⟨Z1349,Z5389,Z1349,Z1349⟩,⟨Z2345,Z6474,Z2345,Z2345⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7632 u64 64),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 Z697 78),Z4600,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u86 Z1531 86),(R Z5536 u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R Z7787 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z969 u87 87),(R Z5022 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5831,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7234 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4108 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 Z1224 86),(R Z5286 u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2219,(R Z6218 u46 46),Z2219,Z2219⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7453,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4368,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨(R Z2426 u15 15),Z6538,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3261,Z7657,Z3261,Z3261⟩⟩,⟨⟨Z740,Z4690,Z740,Z740⟩,⟨Z1592,Z5567,Z1592,Z1592⟩,⟨Z2610,Z6937,Z2610,Z2610⟩,⟨Z3543,(R Z7826 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R Z5047 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5978,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2822 53),(R Z7286 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4222 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5319,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨(R u121 Z3038 121),Z7492,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4405,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1423,Z5473,Z1423,Z1423⟩,⟨(R Z2453 u103 103),(R Z6626 u64 64),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3352,(R Z7701 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z756,(R (R Z4932 u15 15) u87 87),Z756,Z756⟩,⟨(R u32 Z1618 32),(R Z5676 u102 102),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2667,(R Z7000 u64 64),Z2667,Z2667⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4961 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R Z5726 u103 103),Z1741,Z1741⟩,⟨(R u53 Z2722 53),(R Z7081 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1110 86),(R (R Z5224 u87 87) u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u57 Z2095 57),(R Z6086 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2902 104),Z7399,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z517,Z4278,Z517,Z517⟩,⟨Z1330,(R Z5358 u102 102),Z1330,Z1330⟩,⟨Z2322,Z6414,Z2322,Z2322⟩,⟨(R u124 Z3099 124),Z7586,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4517 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1485,Z5505,Z1485,Z1485⟩,⟨Z2493,Z6719,Z2493,Z2493⟩,⟨Z3422,(R Z7759 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3753,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R (R Z4996 u15 15) u102 102),Z922,Z922⟩,⟨(R Z1814 u103 103),Z5795,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2743 117),(R Z7171 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4078 u15 15) u103 103),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1134,(R (R Z5260 u87 87) u103 103),Z1134,Z1134⟩,⟨Z2193,Z6158,Z2193,Z2193⟩,⟨(R u121 Z2934 121),Z7439,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4326 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,Z5396,Z1368,Z1368⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R Z6490 u64 64),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7640,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4628,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1553,Z5551,Z1553,Z1553⟩,⟨Z2560,(R Z6859 u46 46),Z2560,Z2560⟩,⟨Z3489,(R Z7795 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3794,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z978 4),(R Z5029 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5843,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7250,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4194 u87 87),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u57 Z1242 57),(R Z5292 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z6232 u64 64),Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7458,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4378 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1389,(R Z5445 u102 102),Z1389,Z1389⟩,⟨Z2433,(R Z6566 u64 64),Z2433,Z2433⟩,⟨Z3298,(R Z7669 u46 46),Z3298,Z3298⟩⟩,⟨⟨Z744,Z4708,Z744,Z744⟩,⟨(R (R Z1601 u87 87) u96 96),Z5573,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2634,Z6961,Z2634,Z2634⟩,⟨Z3566,(R Z7831 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R (R Z5196 u87 87) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5994,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2859,(R Z7291 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R Z4230 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,Z5323,Z1299,Z1299⟩,⟨(R u42 Z2255 42),(R Z6348 u64 64),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 Z3083 124),(R Z7511 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4418,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u124 Z1435 124),Z5477,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2476 u40 40) u46 46),Z6642,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3359,(R Z7727 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z778 32),(R Z4938 u15 15),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5683 u102 102),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2691 u60 60),(R Z7015 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,(R Z4945 u15 15),Z791,Z791⟩,⟨(R u65 Z1692 65),(R Z5697 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2698,(R Z7036 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z172 68),Z3868,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R Z5202 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 Z2073 104),Z6018,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2890,(R Z7342 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z436,(R Z4249 u87 87),Z436,Z436⟩,⟨(R Z1311 u58 58),Z5332,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u124 Z2276 124),Z6366,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3088 124),(R Z7538 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z640,(R Z4481 u102 102),Z640,Z640⟩,⟨Z1453,Z5484,Z1453,Z1453⟩,⟨(R u104 Z2482 104),Z6678,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3378,Z7736,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u22 22),(R Z4970 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,(R Z5734 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z7117 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3926 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1117 86),(R Z5230 u87 87),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z7422 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z531,Z4291,Z531,Z531⟩,⟨Z1337,(R Z5366 u103 103),Z1337,Z1337⟩,⟨Z2330,(R Z6446 u64 64),Z2330,Z2330⟩,⟨(R u124 Z3104 124),Z7597,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4538 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1498,(R Z5526 u102 102),Z1498,Z1498⟩,⟨(R u104 Z2498 104),Z6784,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3430,(R Z7767 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z942,(R (R Z5004 u15 15) u103 103),Z942,Z942⟩,⟨(R u4 Z1822 4),Z5810,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),Z7193,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z4092 u15 15),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1151,(R Z5277 u87 87),Z1151,Z1151⟩,⟨Z2204,Z6178,Z2204,Z2204⟩,⟨(R u121 Z2939 121),Z7445,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4346,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1374,Z5407,Z1374,Z1374⟩,⟨Z2406,Z6506,Z2406,Z2406⟩,⟨Z3244,Z7645,Z3244,Z3244⟩⟩,⟨⟨Z733,Z4652,Z733,Z733⟩,⟨(R u32 Z1560 32),Z5558,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2582 u58 58),(R Z6900 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3501,(R Z7811 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3805,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z5036 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u53 Z2809 53),(R Z7261 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4200 u87 87),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1268 121),(R Z5299 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,Z6304,Z2234,Z2234⟩,⟨(R u57 Z3015 57),(R Z7470 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z618,Z4392,Z618,Z618⟩,⟨Z1394,(R Z5453 u102 102),Z1394,Z1394⟩,⟨Z2443,(R Z6598 u64 64),Z2443,Z2443⟩,⟨Z3323,(R (R Z7684 u46 46) u64 64),Z3323,Z3323⟩⟩,⟨⟨Z749,(R (R Z4923 u15 15) u87 87),Z749,Z749⟩,⟨(R u32 Z1607 32),(R (R Z5655 u102 102) u103 103),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2649,(R Z6978 u46 46),Z2649,Z2649⟩,⟨Z3579,(R (R Z7850 u46 46) u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u96 96),(R Z4952 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1703 65),(R Z5717 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2703 124),(R Z7052 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3876,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5211 u87 87) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u104 (R (R Z2079 u102 102) u103 103) 104),Z6042,(R u104 (R (R Z2079 u102 102) u103 103) 104),(R u104 (R (R Z2079 u102 102) u103 103) 104)⟩,⟨Z2894,(R Z7366 u46 46),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z467 78),Z4254,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1319,Z5336,Z1319,Z1319⟩,⟨(R Z2290 u106 106),(R Z6386 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3092 124),Z7567,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z651,(R Z4490 u102 102),Z651,Z651⟩,⟨(R Z1469 u61 61),Z5490,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2486,(R Z6690 u46 46),Z2486,Z2486⟩,⟨Z3386,(R Z7740 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z897 86),(R Z4974 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1788,(R Z5743 u103 103),Z1788,Z1788⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7136 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4056 u15 15) u87 87),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1123 86),(R (R Z5249 u87 87) u102 102),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6122,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u57 Z2927 57),Z7429,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z540,Z4310,Z540,Z540⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨Z2339,Z6456,Z2339,Z2339⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7617 u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),Z4589,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5533 u103 103),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6819,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,(R Z7775 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z5008 u15 15) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1834 4),Z5819,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z7220,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4102 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),(R Z5281 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2215,Z6202,Z2215,Z2215⟩,⟨(R u121 Z2943 121),Z7450,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4365,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1378,(R Z5420 u103 103),Z1378,Z1378⟩,⟨Z2413,(R Z6532 u64 64),Z2413,Z2413⟩,⟨Z3258,Z7650,Z3258,Z3258⟩⟩,⟨⟨Z737,Z4672,Z737,Z737⟩,⟨Z1568,Z5562,Z1568,Z1568⟩,⟨Z2607,(R Z6931 u64 64),Z2607,Z2607⟩,⟨Z3524,(R Z7816 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R Z5042 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z5966,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z7274 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4218 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5309 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z6316,Z2238,Z2238⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7484 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4400,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1406 32),(R Z5458 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2450,(R Z6614 u46 46),Z2450,Z2450⟩,⟨Z3339,(R Z7693 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z753,(R (R Z4929 u15 15) u87 87),Z753,Z753⟩,⟨(R u32 Z1612 32),(R Z5672 u102 102),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2663,(R Z6991 u64 64),Z2663,Z2663⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4958 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1723 42),(R Z5721 u103 103),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u124 Z2710 124),Z7073,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3880,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1104 86),(R Z5218 u87 87),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨Z2898,(R Z7392 u46 46),Z2898,Z2898⟩⟩,⟨⟨Z493,(R Z4266 u102 102),Z493,Z493⟩,⟨Z1326,(R Z5355 u102 102),Z1326,Z1326⟩,⟨(R (R Z2319 u46 46) u61 61),Z6402,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u124 Z3096 124),Z7576,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4509 u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1474,Z5498,Z1474,Z1474⟩,⟨Z2490,(R Z6710 u64 64),Z2490,Z2490⟩,⟨Z3415,(R Z7750 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u86 Z908 86),(R (R Z4993 u15 15) u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1799,Z5790,Z1799,Z1799⟩,⟨(R u117 Z2740 117),(R Z7151 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,(R Z4068 u15 15),Z281,Z281⟩,⟨(R u86 Z1127 86),(R (R Z5254 u87 87) u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R Z7433 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z545,Z4316,Z545,Z545⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨Z2346,(R Z6478 u46 46),Z2346,Z2346⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z7633,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4602,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1532 78),(R Z5537 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6839,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R Z7790 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,(R Z5024 u15 15),Z970,Z970⟩,⟨(R u68 Z1853 68),Z5834,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z7237 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4118 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5287 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2220,Z6222,Z2220,Z2220⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7454,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4373 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1386,Z5427,Z1386,Z1386⟩,⟨Z2428,Z6550,Z2428,Z2428⟩,⟨Z3263,(R Z7659 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z741,Z4691,Z741,Z741⟩,⟨Z1595,Z5568,Z1595,Z1595⟩,⟨Z2611,(R Z6942 u46 46),Z2611,Z2611⟩,⟨Z3550,(R Z7827 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R Z5050 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5982,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2833 117),(R Z7287 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4224 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,Z5320,Z1282,Z1282⟩,⟨Z2242,(R Z6334 u46 46),Z2242,Z2242⟩,⟨(R u121 Z3039 121),(R Z7500 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4406,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1424 124),Z5474,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2454,(R Z6628 u64 64),Z2454,Z2454⟩,⟨Z3353,(R Z7704 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z757,(R (R Z4933 u15 15) u87 87),Z757,Z757⟩,⟨(R u32 Z1620 32),(R Z5679 u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2678,(R Z7005 u46 46),Z2678,Z2678⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4962 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5728 u103 103),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2724 53),Z7087,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1113 86),(R Z5226 u87 87),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2121 121),Z6090,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2903,(R Z7410 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z523,Z4281,Z523,Z523⟩,⟨Z1331,(R Z5359 u102 102),Z1331,Z1331⟩,⟨Z2323,Z6418,Z2323,Z2323⟩,⟨(R u124 Z3100 124),(R Z7587 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4520 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1487,(R (R Z5521 u102 102) u103 103),Z1487,Z1487⟩,⟨(R u104 Z2494 104),(R Z6730 u64 64),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3424,Z7760,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z928,(R (R Z4997 u15 15) u102 102),Z928,Z928⟩,⟨Z1815,Z5797,Z1815,Z1815⟩,⟨(R u117 Z2744 117),(R Z7172 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4080 u15 15) u103 103),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1135,(R (R Z5261 u87 87) u103 103),Z1135,Z1135⟩,⟨Z2194,Z6162,Z2194,Z2194⟩,⟨(R u121 Z2935 121),(R Z7440 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4337,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1369,Z5398,Z1369,Z1369⟩,⟨Z2401,(R Z6492 u64 64),Z2401,Z2401⟩,⟨(R (R Z3233 u61 61) u64 64),Z7641,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4630,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1554 32),Z5552,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2572,Z6864,Z2572,Z2572⟩,⟨Z3491,(R Z7796 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R Z5030 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z5846,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7252,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4195 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R Z5293 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z6262,Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z7459,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4380 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1390,(R Z5446 u102 102),Z1390,Z1390⟩,⟨Z2434,(R Z6568 u64 64),Z2434,Z2434⟩,⟨(R u124 Z3307 124),(R Z7672 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z745,Z4718,Z745,Z745⟩,⟨(R Z1602 u96 96),Z5576,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2635,(R Z6967 u46 46),Z2635,Z2635⟩,⟨Z3570,(R Z7832 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3841,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R Z5197 u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,Z5998,Z1995,Z1995⟩,⟨(R (R Z2880 u40 40) u64 64),Z7298,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4234 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,Z5326,Z1300,Z1300⟩,⟨(R Z2267 u60 60),Z6350,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3084 124),(R Z7518 u46 46),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u124 Z1436 124),Z5480,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6646,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3372,(R Z7728 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4940 u15 15) u102 102),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5686 u102 102),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2692 u60 60),(R Z7021 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z793,(R Z4947 u15 15),Z793,Z793⟩,⟨(R u65 Z1694 65),(R Z5698 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,Z7038,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z173 68),Z3873,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1044 u22 22),(R Z5207 u87 87),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2076 104),Z6022,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2891 104),Z7353,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z440,(R Z4250 u87 87),Z440,Z440⟩,⟨(R Z1313 u58 58),Z5333,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u124 Z2278 124),Z6370,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3089 124),(R Z7545 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z641,(R Z4484 u102 102),Z641,Z641⟩,⟨Z1459,Z5487,Z1459,Z1459⟩,⟨Z2483,Z6682,Z2483,Z2483⟩,⟨Z3382,(R Z7737 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,(R Z4971 u15 15),Z888,Z888⟩,⟨Z1770,(R Z5737 u103 103),Z1770,Z1770⟩,⟨(R u53 Z2731 53),(R Z7127 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3942,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1118 86),(R Z5231 u87 87),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2131 u106 106),Z6110,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2921 57),Z7423,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z532,Z4294,Z532,Z532⟩,⟨Z1338,(R Z5367 u103 103),Z1338,Z1338⟩,⟨Z2332,(R Z6448 u64 64),Z2332,Z2332⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7601 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4540 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1499,(R Z5527 u102 102),Z1499,Z1499⟩,⟨Z2499,(R Z6789 u46 46),Z2499,Z2499⟩,⟨Z3441,(R Z7768 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z952,(R (R Z5005 u15 15) u103 103),Z952,Z952⟩,⟨(R u4 Z1827 4),Z5813,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),Z7197,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R Z4096 u15 15),Z334,Z334⟩,⟨Z1182,(R Z5278 u87 87),Z1182,Z1182⟩,⟨Z2207,Z6182,Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7446,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4350,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,Z5411,Z1375,Z1375⟩,⟨Z2407,(R Z6518 u46 46),Z2407,Z2407⟩,⟨Z3247,Z7647,Z3247,Z3247⟩⟩,⟨⟨Z734,Z4656,Z734,Z734⟩,⟨(R u32 Z1562 32),Z5559,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2585 u58 58),Z6902,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3503,(R Z7812 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z5037 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),Z5954,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),(R Z7264 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4206 u87 87) u102 102),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1270 121),(R Z5302 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z6306,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7479 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z619,Z4394,Z619,Z619⟩,⟨(R u32 Z1395 32),(R Z5455 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2446,(R Z6600 u64 64),Z2446,Z2446⟩,⟨Z3327,(R Z7686 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z750,(R (R (R Z4925 u15 15) u87 87) u102 102),Z750,Z750⟩,⟨(R u32 Z1608 32),(R (R Z5656 u102 102) u103 103),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2659,Z6979,Z2659,Z2659⟩,⟨Z3581,(R (R Z7851 u46 46) u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4954 u15 15) u102 102),Z811,Z811⟩,⟨Z1706,(R Z5718 u103 103),Z1706,Z1706⟩,⟨(R u124 Z2706 124),Z7070,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3877,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z5214 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 (R (R Z2080 u102 102) u103 103) 104),Z6046,(R u104 (R (R Z2080 u102 102) u103 103) 104),(R u104 (R (R Z2080 u102 102) u103 103) 104)⟩,⟨(R u104 Z2895 104),(R Z7373 u46 46),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z472 78),Z4257,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1320,Z5339,Z1320,Z1320⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,⟨(R u124 Z3093 124),Z7568,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4493 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1470 u61 61),Z5493,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2487,(R Z6694 u46 46),Z2487,Z2487⟩,⟨Z3390,(R Z7744 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R Z4975 u15 15),Z899,Z899⟩,⟨Z1789,(R Z5746 u103 103),Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R Z7141 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4058 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1124 86),(R (R Z5250 u87 87) u102 102),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6126,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u57 Z2928 57),(R Z7430 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z541,Z4312,Z541,Z541⟩,⟨Z1344,Z5383,Z1344,Z1344⟩,⟨Z2342,Z6462,Z2342,Z2342⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7627 u46 46),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4590,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u62 Z1507 62),(R Z5534 u103 103),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3447,(R Z7778 u46 46),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z967,(R (R Z5011 u15 15) u103 103),Z967,Z967⟩,⟨(R u4 Z1838 4),Z5822,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7226 u64 64),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4104 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u22 22),(R Z5284 u87 87),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2216,Z6206,Z2216,Z2216⟩,⟨(R u121 Z2944 121),Z7451,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4366,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1379,Z5423,Z1379,Z1379⟩,⟨Z2415,Z6534,Z2415,Z2415⟩,⟨Z3259,(R Z7651 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z738,Z4674,Z738,Z738⟩,⟨Z1571,Z5565,Z1571,Z1571⟩,⟨Z2608,Z6934,Z2608,Z2608⟩,⟨Z3538,(R Z7817 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z5043 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z5970,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),(R Z7277 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4220 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5315 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z6318,Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R (R Z7485 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4402,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1418 u60 60),(R Z5460 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2451 u103 103),Z6618,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3341,Z7694,Z3341,Z3341⟩⟩,⟨⟨Z754,(R (R Z4930 u15 15) u87 87),Z754,Z754⟩,⟨(R u32 Z1614 32),(R Z5674 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z6992,Z2665,Z2665⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4959 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5724 u103 103),Z1724,Z1724⟩,⟨Z2715,Z7077,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1105 86),(R Z5221 u87 87),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6070,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u104 Z2899 104),(R (R Z7394 u46 46) u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4270 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1328,(R Z5356 u102 102),Z1328,Z1328⟩,⟨(R (R Z2320 u46 46) u61 61),Z6406,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u124 Z3097 124),(R Z7577 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4510 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1476,Z5499,Z1476,Z1476⟩,⟨(R u104 Z2491 104),(R Z6712 u64 64),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3417,Z7751,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R (R Z4994 u15 15) u102 102),Z914,Z914⟩,⟨Z1805,Z5791,Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z7167 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4074 u15 15) u102 102),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1128 86),(R (R Z5257 u87 87) u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2190,Z6150,Z2190,Z2190⟩,⟨(R u121 Z2932 121),Z7434,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R Z4321 u102 102),Z546,Z546⟩,⟨Z1362,Z5391,Z1362,Z1362⟩,⟨Z2347,Z6486,Z2347,Z2347⟩,⟨Z3211,Z7634,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z699 78),Z4620,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5538 u103 103),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7791 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z973 4),(R Z5025 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5839,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7243,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4120 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z5288 u87 87),Z1235,Z1235⟩,⟨Z2221,Z6226,Z2221,Z2221⟩,⟨(R u121 Z2981 121),Z7456,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4374 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1387,Z5430,Z1387,Z1387⟩,⟨Z2430,(R Z6554 u46 46),Z2430,Z2430⟩,⟨(R u124 Z3295 124),(R Z7663 u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z742,Z4692,Z742,Z742⟩,⟨Z1598,Z5571,Z1598,Z1598⟩,⟨Z2613,(R Z6945 u64 64),Z2613,Z2613⟩,⟨Z3563,(R Z7828 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R Z5053 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5986,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2834 117),(R Z7288 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4226 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5321,Z1288,Z1288⟩,⟨(R u42 Z2243 42),Z6342,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3040 121),Z7502,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4408,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 Z1429 124),Z5475,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2461,Z6634,Z2461,Z2461⟩,⟨Z3355,(R Z7708 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R Z4936 u15 15) u87 87),Z758,Z758⟩,⟨(R u32 Z1623 32),(R Z5680 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2688 u60 60),Z7006,(R Z2688 u60 60),(R Z2688 u60 60)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z859,(R Z4965 u15 15),Z859,Z859⟩,⟨(R Z1762 u106 106),(R Z5731 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),(R Z7094 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3885,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1114 86),(R Z5227 u87 87),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2904 104),Z7411,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z525,Z4284,Z525,Z525⟩,⟨Z1334,(R Z5362 u102 102),Z1334,Z1334⟩,⟨Z2325,Z6422,Z2325,Z2325⟩,⟨(R u124 Z3101 124),Z7588,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4521 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1495,(R Z5523 u102 102),Z1495,Z1495⟩,⟨(R u104 Z2495 104),Z6733,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3425,(R Z7762 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3758,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,(R (R Z4998 u15 15) u102 102),Z935,Z935⟩,⟨(R Z1816 u103 103),Z5801,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2745 117),Z7190,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4086 u15 15),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1137,(R (R Z5263 u87 87) u103 103),Z1137,Z1137⟩,⟨Z2195,(R Z6166 u64 64),Z2195,Z2195⟩,⟨(R u121 Z2936 121),Z7441,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4338,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1370,Z5399,Z1370,Z1370⟩,⟨Z2402,Z6494,Z2402,Z2402⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7642 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4632,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1555 32),Z5553,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2573,(R Z6877 u64 64),Z2573,Z2573⟩,⟨Z3493,(R Z7799 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3799,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z5031 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5849,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2806,(R Z7253 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R Z4196 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1250 57),(R Z5294 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,Z6294,Z2228,Z2228⟩,⟨(R u57 Z3012 57),(R Z7460 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4385,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1391,(R Z5447 u102 102),Z1391,Z1391⟩,⟨Z2437,Z6570,Z2437,Z2437⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7681 u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨Z746,Z4720,Z746,Z746⟩,⟨(R (R Z1603 u87 87) u96 96),Z5577,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2639,Z6968,Z2639,Z2639⟩,⟨Z3574,(R Z7843 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3854,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1023,(R Z5199 u87 87),Z1023,Z1023⟩,⟨(R Z1998 u40 40),Z6002,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2881 u64 64),(R Z7303 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4236 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5328 u102 102),Z1302,Z1302⟩,⟨Z2273,Z6354,Z2273,Z2273⟩,⟨(R u124 Z3085 124),Z7522,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z637,(R (R Z4469 u102 102) u103 103),Z637,Z637⟩,⟨(R Z1441 u96 96),Z5481,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6650 u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3373,(R (R Z7729 u46 46) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4941 u15 15) u103 103),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1659,(R Z5687 u102 102),Z1659,Z1659⟩,⟨Z2693,(R Z7030 u64 64),Z2693,Z2693⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37022 ok37022)
