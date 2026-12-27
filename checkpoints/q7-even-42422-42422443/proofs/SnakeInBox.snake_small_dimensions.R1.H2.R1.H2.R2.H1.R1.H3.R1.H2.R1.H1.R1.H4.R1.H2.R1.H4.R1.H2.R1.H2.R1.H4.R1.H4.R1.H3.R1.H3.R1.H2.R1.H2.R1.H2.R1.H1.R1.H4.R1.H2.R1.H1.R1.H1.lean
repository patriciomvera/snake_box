import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s38531 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260753) (lf 7231817313704694988822) (lf 286725)) (node (lf 3825541159) (lf 1035951068658057312) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 7896125300132025040954) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1022431474555158548) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3473785) (lf 140750106083354) (lf 2885787659)) (node (lf 16040583345) (lf 7527109346167288709164) (lf 16040583345) (lf 16040583345)) (node (lf 132505178579145) (lf 8412679180088710447180) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 1022424879364341808) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147925139) (lf 1080962875541815348) (lf 140748629180454) (lf 12147925139)) (node (lf 34638441930791) (lf 981883680853508148) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 8265123247394833252438) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 17181728860) (lf 2072827) (lf 2072827))) (node (node (lf 270363) (lf 981896874993221639) (lf 140750777450566) (lf 270363)) (node (lf 69823216705591) (lf 102259816349750) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 9371981942711529554020) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 7305658328797149446158) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3490139) (lf 7969786155846221561878) (lf 1335435)) (node (lf 15637815465) (lf 1144039658604183652) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1144016568389845050) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 140752723296278) (lf 1859755) (lf 1859755))) (node (node (lf 11611021453) (lf 3473791) (lf 7231952427191074488352) (lf 11611021453)) (node (lf 7583703081) (lf 918828890037256236) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 9298167931624653324364) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 972878682836893752) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 119852807667717) (lf 1153025970023153712) (lf 5972893719)) (node (lf 3825655849) (lf 9371783757939645825076) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 9371972927815693402198) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975676) (lf 828739303424589836) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 516111) (lf 1144026464598868044) (lf 1153035866970128452) (lf 516111)) (node (lf 97322144410151951708749891) (lf 1080976068271767606) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134705812644037) (lf 1144052852273938552) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391789) (lf 855762000700489742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 122887) (lf 3408231) (lf 7969849206241004863510) (lf 122887)) (node (lf 12550758563) (lf 138547391594616) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 8412724206189379584058) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177957) (lf 124807187529760) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 963864887183458348) (lf 1153029267484344352) (lf 3288604689)) (node (lf 3959840803) (lf 9298122878036193493036) (lf 3959840803) (lf 3959840803)) (node (lf 1531272257321074708) (lf 981902372551442510) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 9224480056518695862450) (lf 124809066807384) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 138547525812278) (lf 140750106329144) (lf 14564139161)) (node (lf 11585104751532957909034) (lf 1144013269854961716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6107619407) (lf 8486529214475047567450) (lf 6107619407) (lf 6107619407)) (node (lf 141304224686305) (lf 666610816350584846) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12013854883) (lf 139646433083399) (lf 140753058463836) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 1080981565829988406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1022431474018287628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522871) (lf 1153003977911222292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384583) (lf 3441009) (lf 6789122479731647971354) (lf 1384583)) (node (lf 103915728511117) (lf 8855247897879028072492) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 9298239979323086733370) (lf 7449747535) (lf 7449747535)) (node (lf 8523735119) (lf 1022435873675477028) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127763) (lf 1144008872412823596) (lf 7231952429390097743908) (lf 1812127763)) (node (lf 101716973740197) (lf 9298185928430976794668) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270018969750) (lf 1135030259721961550) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113039213253971785714155574) (lf 140752723673156) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10403094669) (lf 1080966174076698682) (lf 1153035866164822072) (lf 10403094669)) (node (lf 12685107373) (lf 1008905280631341108) (lf 12685107373) (lf 12685107373)) (node (lf 6510288929) (lf 8855464099248444571744) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 6789095451536813932558) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 1026940570868416602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1035953265466703926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 1022431474152505358) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 855787293226024980) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 6493974572352735019030) (lf 286731)) (node (lf 7046766629) (lf 1135030260460388448) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 8486421110491804434490) (lf 15638012101) (lf 15638012101)) (node (lf 1007659) (lf 140752723279892) (lf 1007659) (lf 1007659))) (node (node (lf 10403029131) (lf 3219847) (lf 1153025968546758682) (lf 10403029131)) (node (lf 12819161231) (lf 8264979109117012951084) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353681) (lf 9298122895628379537484) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 1044959919931719728) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691192343) (lf 1144013270325116980) (lf 828759094633889840) (lf 3691192343)) (node (lf 30239992635415) (lf 1080962874132054068) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869851) (lf 9298140915524447191126) (lf 6241869851) (lf 6241869851)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 4228128783) (lf 1026932874287022156) (lf 118759873019992) (lf 4228128783)) (node (lf 17047216314) (lf 1026922976333217846) (lf 17047216314) (lf 17047216314)) (node (lf 811043) (lf 1135032458745413732) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 7010591488410552565774) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3440993) (lf 846777895082197014) (lf 1597603)) (node (lf 3020251171) (lf 1135033558995271782) (lf 3020251171) (lf 3020251171)) (node (lf 14698504331) (lf 8486466146488078221370) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 103364428587034) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5301739535) (lf 810742494416699397) (lf 1153022670414479392) (lf 5301739535)) (node (lf 11879686289) (lf 981879282807193644) (lf 11879686289) (lf 11879686289)) (node (lf 6241853523) (lf 1026932873280389196) (lf 6241853523) (lf 6241853523)) (node (lf 2023669) (lf 1044936275599843384) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 123154228576310) (lf 1153030368069730352) (lf 3825475609)) (node (lf 8120639541) (lf 8265060178308352278580) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057741) (lf 1080981566367072342) (lf 68725987057741) (lf 68725987057741)) (node (lf 8523735103) (lf 7231979437793722482700) (lf 8523735103) (lf 8523735103))) (node (node (lf 794657) (lf 119852807864327) (lf 1153049061109858372) (lf 794657)) (node (lf 13624729795) (lf 119852807864374) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1022399588180606988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211569) (lf 1153030365788028942) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3211625) (lf 882787996511272982) (lf 1171591)) (node (lf 26941055131661) (lf 139646433427463) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 9298167921729048674362) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 1022431475360464928) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 1026915279751708677) (lf 7969930276531855818784) (lf 10805715087)) (node (lf 12148170915) (lf 8486484153190006341676) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 117655797940302) (lf 48934106587159) (lf 48934106587159)) (node (lf 138554908639412) (lf 127558584074344) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 50031738707987) (lf 139647037456438) (lf 855785090444673080) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 963869284357554228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 745551) (lf 9371972930014716657754) (lf 745551) (lf 745551)) (node (lf 141304291786976) (lf 6493929531958414721038) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 55528894341157) (lf 1008923973335646294) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1008926169741606966) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1022398488803180558) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 1153009475469443092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3359091) (lf 1153009475872096282) (lf 1384581)) (node (lf 6936768500368374268044) (lf 837764092583657516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 9372080998813587701818) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 140752723410980) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 837768495797583924) (lf 103365099618340) (lf 12013707411)) (node (lf 101716973625493) (lf 9298194935630231552044) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 125352379449422) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 1044959921408114758) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12684894357) (lf 102262634921991) (lf 140749837140024) (lf 12684894357)) (node (lf 139100905971885) (lf 1026919679140855860) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 8855473106447699329120) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 693632414114856974) (lf 3195149) (lf 3195149))) (node (node (lf 56628540137507) (lf 1080983764853276679) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899528773) (lf 1144039658134208566) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 140752723230734) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162439) (lf 140750106034196) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 7231844335302459260950) (lf 1138821)) (node (lf 11342766245) (lf 1035953267547095140) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 103364160151574) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 3441021) (lf 7969732118148251156512) (lf 11476885643)) (node (lf 1071953479747289230) (lf 837764096744439852) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1080987069898653840) (lf 8486484170782192386124) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9445818464107210014928) (lf 103366442049592) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 83573018345606) (lf 102263641554998) (lf 936852088397889584) (lf 83573018345606)) (node (lf 93694038668630720082395158) (lf 7527109350565335220276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 137453652033690) (lf 8855446079352376918102) (lf 137453652033690) (lf 137453652033690)) (node (lf 1711436586065690716) (lf 7231844329804901122060) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 4228079639) (lf 112159112495180) (lf 140753059151976) (lf 4228079639)) (node (lf 3825606689) (lf 1135009369000722486) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 9298240003512342544486) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 7969822180245194080270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3539297) (lf 7969822184643240591382) (lf 172037)) (node (lf 10994520700901422022666) (lf 131950456012912) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 51132727140421) (lf 9371909862027747311674) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 1022435873004388378) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 94566925910060) (lf 103364831182880) (lf 1187857)) (node (lf 132503030833297) (lf 94566053691436) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241804309) (lf 1035940072535146572) (lf 6241804309) (lf 6241804309)) (node (lf 2007219) (lf 140749837393976) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 126452763508790) (lf 140749300269104) (lf 10805780631)) (node (lf 101716906541208) (lf 9371864822732938641460) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523620443) (lf 1144031961552978006) (lf 8523620443) (lf 8523620443)) (node (lf 1153061709118619886) (lf 972854491500707852) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 2617548835) (lf 126452897726542) (lf 8560262136579375169606) (lf 2617548835)) (node (lf 1613893) (lf 131948912164918) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022408384273760268) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 972855591012335630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3359083) (lf 936831192039817238) (lf 204807)) (node (lf 11068532859376786292748) (lf 1144052852273938439) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 1026922977675739194) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 140752723378208) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 1080958477495304236) (lf 972865486616985632) (lf 11879456909)) (node (lf 837768498751226002) (lf 9371927868729675431980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839052823) (lf 1026940568519524430) (lf 5839052823) (lf 5839052823)) (node (lf 8121147479) (lf 1022424880303865918) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 963872583764852794) (lf 7969876246530466807864) (lf 12550627467)) (node (lf 105015911211163) (lf 8412697181293080428596) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040471) (lf 9371981937213971415130) (lf 1040471) (lf 1040471)) (node (lf 3260675) (lf 7231799294908138962958) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499043) (lf 117656670634070) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 119854821228598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 1022407284896333838) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 846773496901402644) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3506547) (lf 1153018271965249562) (lf 1646737)) (node (lf 8707709974640019669132) (lf 981879282806997036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 1026932871938031692) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 1022425978204897318) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 963869285229969460) (lf 1153040262869221412) (lf 14161207443)) (node (lf 134702859460757) (lf 9372026947921477763116) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901657) (lf 1135033558256894030) (lf 8120901657) (lf 8120901657)) (node (lf 1693419988264484952) (lf 140752723771472) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 87971266199692) (lf 1144016568389681157) (lf 104466221858878) (lf 87971266199692)) (node (lf 1564735) (lf 9298194940028278063156) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 1080987063925211232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 846764700405596174) (lf 3162383) (lf 3162383))) (node (node (lf 10847144912192706764806) (lf 1135026961791287386) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416069) (lf 1144040757645852726) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 1022407285298987028) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342663) (lf 1153035863748902932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 8560009908611962896406) (lf 1204359)) (node (lf 11879653541) (lf 125353252028516) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1035930175722340410) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 972859989528608790) (lf 1958115) (lf 1958115))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 792721501521838112) (lf 9887797105876965343236)) (node (lf 1450033) (lf 7896125292435443646508) (lf 1450033) (lf 1450033)) (node (lf 712787) (lf 9371927886321861476428) (lf 712787) (lf 712787)) (node (lf 9445818464106941382832) (lf 1022424879901212728) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1253401) (lf 9060335670) (lf 140750106263600) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 8264979113515059462196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321755) (lf 8486529212276024311894) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719037) (lf 1153018271025725452) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 516123) (lf 1135019265344110668) (lf 972881979291402302) (lf 516123)) (node (lf 1441185969377509408) (lf 981896874993221686) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 13134568226422340206660) (lf 9372081023002843512934) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309863) (lf 103363623223310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3457381) (lf 891816090379272214) (lf 1220741)) (node (lf 11611234443) (lf 1144046255204073477) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 8855419042361449857082) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 1022408385615937568) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 837764097751072812) (lf 8560145022098342395936) (lf 5435957263)) (node (lf 3959857203) (lf 8265105209906579554348) (lf 3959857203) (lf 3959857203)) (node (lf 5973254165) (lf 9372026965513663807564) (lf 5973254165) (lf 5973254165)) (node (lf 2056419) (lf 108864268427334) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 8926462006) (lf 936852088934760504) (lf 12416393365)) (node (lf 12416516248) (lf 1026919677798498356) (lf 12416516248) (lf 12416516248)) (node (lf 794711) (lf 8855446081551400173658) (lf 794711) (lf 794711)) (node (lf 1148555360443678910) (lf 5534689832924518449166) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 87650737709102135901454371) (lf 131950455947342) (lf 972891874896052304) (lf 87650737709102135901454371)) (node (lf 97926681079912863791333380) (lf 981902372551442486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 103363489062924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 5682272796012252938260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598033) (lf 3539307) (lf 1153040261929697302) (lf 598033)) (node (lf 95119232770189) (lf 810742496161595436) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1035930176930496570) (lf 5436465227) (lf 5436465227)) (node (lf 8523751535) (lf 124807187562532) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 1135001673158066220) (lf 140748226527264) (lf 14027202705)) (node (lf 31339638464533) (lf 9298167914032467279916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068102) (lf 1135026961187029070) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800631) (lf 1022431477776384068) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 1008908580038639674) (lf 7674737348549831868472) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 9298140896832749518900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321753) (lf 1135026961187274842) (lf 6510321753) (lf 6510321753)) (node (lf 3383707) (lf 8559964868217642598414) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 1144031962157006934) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1080987063388209206) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 103363623280654) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 7231952420594004721684) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454317793767374980) (lf 3375481) (lf 7969822186842263846938) (lf 7379454317793767374980)) (node (lf 12819243175) (lf 1080958476085542956) (lf 12819243175) (lf 12819243175)) (node (lf 101553901283135817486237712) (lf 1135019264605536332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 140752723427366) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 981883680853491719) (lf 1044938478783889446) (lf 1220629)) (node (lf 9002839869819446395028) (lf 837768490630168628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 1144046255204073550) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 140751984681048) (lf 1024123) (lf 1024123))) (node (node (lf 103364831641740) (lf 112159112151116) (lf 107764756742212) (lf 103364831641740)) (node (lf 516151) (lf 1135006070466347060) (lf 516151) (lf 516151)) (node (lf 123709555343520) (lf 9372081019704308629600) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277077) (lf 7969714093854136991758) (lf 3277077) (lf 3277077))) (node (node (lf 1035920284480454790) (lf 1144034161046044762) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 138546787582006) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 103364025933844) (lf 1007725) (lf 1007725)) (node (lf 3490125) (lf 5903651740395191353366) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 7969687076654419230742) (lf 155655)) (node (lf 7046766631) (lf 123154228772960) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 8043699252721969889338) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1022435872601735188) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 3506553) (lf 7231979445490303877146) (lf 5033271307)) (node (lf 16040468623) (lf 837764093925867564) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353741) (lf 8486466156383682871372) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 1022431476434206768) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147957909) (lf 98964972961844) (lf 846777896827027504) (lf 12147957909)) (node (lf 65425170178103) (lf 1008905279020384308) (lf 65425170178103) (lf 65425170178103)) (node (lf 123159866572952) (lf 8486484176279750525014) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089211) (lf 140753059471464) (lf 2089211) (lf 2089211))) (node (node (lf 2214780943) (lf 981896878013235276) (lf 972891881338503248) (lf 2214780943)) (node (lf 8523341883) (lf 963872580610506806) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 1080989262948466788) (lf 827491) (lf 827491)) (node (lf 3359011) (lf 1153012773601722382) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597579) (lf 3539291) (lf 792716003963699222) (lf 1597579)) (node (lf 15637881001) (lf 1144039658738401380) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 8043744288718243676218) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 1022405086678351898) (lf 2056395) (lf 2056395))) (node (node (lf 13758505101) (lf 3539327) (lf 7674674284960909033504) (lf 13758505101)) (node (lf 7583703057) (lf 9298077842039919706156) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 101161714286648) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 119855693643830) (lf 7969876242132420296752) (lf 2214797333)) (node (lf 3825655833) (lf 918833285265195060) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605901) (lf 8855473100950141190230) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910140) (lf 1153022669072302092) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1318945) (lf 117653516173319) (lf 972885277826285636) (lf 1318945)) (node (lf 13356277955) (lf 112158239719478) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 16845865059) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440941) (lf 1153025967741452302) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3424615) (lf 855766398747000854) (lf 188423)) (node (lf 12550758539) (lf 138547525812344) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 8486511182484352008250) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517101) (lf 1022421579755667488) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436088337) (lf 963864887317676076) (lf 891800693324169248) (lf 5436088337)) (node (lf 3959840787) (lf 9371909854331165917228) (lf 3959840787) (lf 3959840787)) (node (lf 1531274456344330260) (lf 1008923970718318670) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16980549861) (lf 12617277532) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 139646432886789) (lf 7231979461982978293816) (lf 1269787)) (node (lf 11585104751532957909018) (lf 8043744285419708792884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523571287) (lf 8855464095949909688410) (lf 8523571287) (lf 8523571287)) (node (lf 141304291885296) (lf 1153002877996924942) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8338730055520019054755) (lf 139647037456462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 117655797940278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 1022435872064864268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 5903651739295679725588) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3457393) (lf 7010483408616565243930) (lf 1646727)) (node (lf 130304812916909) (lf 810742498980167724) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465167) (lf 9372026955618059157562) (lf 5436465167) (lf 5436465167)) (node (lf 16175194343) (lf 972867687720615972) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 98964972421172) (lf 828752497564123172) (lf 3422773267)) (node (lf 101716973740181) (lf 9371972904725949218860) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 1144037459110920270) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783975) (lf 1022431477910601798) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845205) (lf 1080966174210916410) (lf 972878680756518968) (lf 12684845205)) (node (lf 139100906021037) (lf 9298167918430513791028) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 1026943868396666976) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 7010456380421731205134) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113757855876) (lf 1035947770123173978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575462789254) (lf 1080989262411497526) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404901) (lf 1022435872199081998) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490115) (lf 882808890990297108) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 6789122477532624715798) (lf 548875)) (node (lf 3825606697) (lf 1144037459580928096) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 8855355991966666555450) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1022405086409916438) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3375485) (lf 1153035864151556122) (lf 13624254603)) (node (lf 16040583311) (lf 8412553061706957799468) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069898653896) (lf 9371909871923351961676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314353) (lf 140752723509296) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691175955) (lf 1144013270459334708) (lf 8560118009296671146032) (lf 3691175955)) (node (lf 34638307581975) (lf 98964100005940) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 9371927891819419615318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1711436586065690716) (lf 1153002877862707212) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 270351) (lf 1035940073541779532) (lf 140751985410136) (lf 270351)) (node (lf 4228325425) (lf 1035930175722176566) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 1144039658134372452) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 7231952417295469838350) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7010591492808599076886) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144040757645852677) (lf 3959791659) (lf 3959791659)) (node (lf 981896882577490058) (lf 8855401027962940342330) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941613) (lf 1022424877887946778) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 810742499852582956) (lf 855787294031331360) (lf 5301723147)) (node (lf 16174686381) (lf 1008900880974069804) (lf 16174686381) (lf 16174686381)) (node (lf 5973368901) (lf 9298185946023162839116) (lf 5973368901) (lf 5973368901)) (node (lf 2056437) (lf 1044959920468590648) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 123154362794038) (lf 1153035865627951152) (lf 5972959257)) (node (lf 8120639529) (lf 8855355988668131672116) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 9298239994716249522262) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 7969876222341210996748) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813465) (lf 119855827861582) (lf 936857580318883910) (lf 15100813465)) (node (lf 14161600707) (lf 123151745400886) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1022401787203895308) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244337) (lf 936826793993306126) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3260777) (lf 1153029266813255702) (lf 1237127)) (node (lf 24741897609229) (lf 139647037456504) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 9371954898024021098554) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 1022435873407041568) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 1026915281966759980) (lf 936836689597956128) (lf 11879456911)) (node (lf 12148170899) (lf 8855419034664868462636) (lf 12148170899) (lf 12148170899)) (node (lf 5973401671) (lf 1135024762163740750) (lf 5973401671) (lf 5973401671)) (node (lf 2023543) (lf 17181409379) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707979) (lf 918836587491065914) (lf 8560145035292481929272) (lf 50031738707979)) (node (lf 105016045559987) (lf 9298122882434240004148) (lf 105016045559987) (lf 105016045559987)) (node (lf 1040475) (lf 8855473103149164445786) (lf 1040475) (lf 1040475)) (node (lf 141304157569248) (lf 6789077437138304417806) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 88253503491431971867082756) (lf 1026938371845161046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 1026940568519524406) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 1022399588314824718) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440955) (lf 6789140490831622602772) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3391859) (lf 6789194537325686030362) (lf 1646725)) (node (lf 8707709976289488486564) (lf 918828887084285996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 963882476215320652) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 103365233893414) (lf 1958119) (lf 1958119))) (node (node (lf 14161191059) (lf 918833288956182580) (lf 140750106165284) (lf 14161191059)) (node (lf 134702591025317) (lf 9371981911925203976236) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 1135032458745249870) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 1022435876628267088) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12684894349) (lf 102263642062906) (lf 1153049060304551992) (lf 12684894349)) (node (lf 16980091061) (lf 9298185932829023305780) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 1035951067651424352) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 1153006176531857422) (lf 3244301) (lf 3244301))) (node (node (lf 10846928731713944436742) (lf 1080983766396960858) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436416071) (lf 1080990361923141686) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 1022399588717477908) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227975) (lf 1153029266679037972) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 7674566193072293806102) (lf 1204357)) (node (lf 11879653543) (lf 1035953267681312868) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 981886979388588090) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 124807187447830) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3473789) (lf 1153012774809681952) (lf 13624369291)) (node (lf 1071961176731369614) (lf 9297996777246626889772) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1080987069898621072) (lf 8855419052257054507084) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014896) (lf 855785090914435128) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 963853893275631750) (lf 112159112134710) (lf 972880885416919088) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 837768491972378676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 137453651968154) (lf 1008923972329013334) (lf 137453651968154) (lf 137453651968154)) (node (lf 1711436586065690716) (lf 7674566187574735667212) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 221207) (lf 112158239719431) (lf 8560172060188781084734) (lf 221207)) (node (lf 175926021652528) (lf 1144016568389681206) (lf 175926021652528) (lf 175926021652528)) (node (lf 1876069) (lf 9372026979807314968678) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 828740402936217614) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3375461) (lf 828744800982728726) (lf 303109)) (node (lf 1417387) (lf 1135039056419192944) (lf 1417387) (lf 1417387)) (node (lf 44535388872717) (lf 8265123232001670463546) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 124804905271322) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 94567060127788) (lf 140750106132512) (lf 1140973581)) (node (lf 1080961228892078224) (lf 1135001672419491884) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5570600981) (lf 9371981929517390020684) (lf 5570600981) (lf 5570600981)) (node (lf 2023651) (lf 124807321976894) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 126452897726518) (lf 1153049059767681072) (lf 12416393367)) (node (lf 12416614568) (lf 963869282075787316) (lf 12416614568) (lf 12416614568)) (node (lf 794715) (lf 9372081014206750490710) (lf 794715) (lf 794715)) (node (lf 9445881521099734106302) (lf 1153040261258608652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2885984291) (lf 131948912164869) (lf 1153040265150922822) (lf 2885984291)) (node (lf 6778560579) (lf 8053702710) (lf 6778560579) (lf 6778560579)) (node (lf 65427989127207) (lf 1022413881831981068) (lf 65427989127207) (lf 65427989127207)) (node (lf 3391797) (lf 1153040261392826382) (lf 3391797) (lf 3391797)))) (node (node (node (lf 204805) (lf 3391851) (lf 1153035863883120662) (lf 204805)) (node (lf 11068532857727317475340) (lf 1144052852877934716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027697804) (lf 9298185936127558189114) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906480301) (lf 1022408385884373028) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 1080958477629521964) (lf 8560262115688654241824) (lf 14026940557)) (node (lf 1482805) (lf 8412724198492798189612) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1035947767908483150) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 972881979761164350) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 963872583899070522) (lf 882806688208945208) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8486484157588052852788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1040463) (lf 1080983765390327898) (lf 1040463) (lf 1040463)) (node (lf 3416479) (lf 7674521152677973508110) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565667) (lf 117656804851798) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1135026961187029046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1022408384407977998) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 1153018271562596372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3539315) (lf 846777895350632474) (lf 1384601)) (node (lf 8707709976289488437388) (lf 1008900880973873196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 1035940071326990412) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1022431475763118118) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 963869282075574279) (lf 140748494962724) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 1135001672419835948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 1144040757645852750) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1693419988264484920) (lf 118753900331096) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 103364831690900) (lf 1144016568860000314) (lf 140750240579646) (lf 103364831690900)) (node (lf 4228341815) (lf 1080962874669400116) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441441) (lf 9298240000213807661152) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211535) (lf 7010483402019495477262) (lf 3211535) (lf 3211535))) (node (node (lf 11342766243) (lf 1135026961187028999) (lf 11342766243) (lf 11342766243)) (node (lf 5973286981) (lf 131949449314358) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 1022408384810631188) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375437) (lf 1153040261795479572) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1153009475603660822) (lf 1335431)) (node (lf 12416524453) (lf 125353386246244) (lf 12416524453) (lf 12416524453)) (node (lf 5302214667) (lf 1080966172667134010) (lf 5302214667) (lf 5302214667)) (node (lf 1958091) (lf 1022435872735952918) (lf 1958091) (lf 1958091))) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 1153018272367902752) (lf 9887797121270329483268)) (node (lf 3288703017) (lf 8043699245025388494892) (lf 3288703017) (lf 3288703017)) (node (lf 745555) (lf 8412724216084984234060) (lf 745555) (lf 745555)) (node (lf 9445818463007429755056) (lf 1022431476971077688) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1677910037) (lf 117656670355510) (lf 7674701315354766327856) (lf 1677910037)) (node (lf 1515577) (lf 8855274923874838855732) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 8855464093750886432854) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653501) (lf 846777894411108364) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4228046863) (lf 1144026463994478597) (lf 1153040264614051902) (lf 4228046863)) (node (lf 175925618933792) (lf 1008918473160097846) (lf 175925618933792) (lf 175925618933792)) (node (lf 13134568226422340206628) (lf 1135039055815180400) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162411) (lf 140750105985038) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1351813) (lf 3506533) (lf 972880883672088598) (lf 1351813)) (node (lf 1400995) (lf 1144046255673950320) (lf 1400995) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 981886981401952314) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 1022413883174158368) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 918828890909671468) (lf 1153025968949411872) (lf 2214731789)) (node (lf 3557187619) (lf 8486466138791496826924) (lf 3557187619) (lf 3557187619)) (node (lf 6241689621) (lf 1135019264605880396) (lf 6241689621) (lf 6241689621)) (node (lf 1859795) (lf 114361826566224) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 8053506055) (lf 972880885953790008) (lf 14563877013)) (node (lf 101716906541208) (lf 1080962874132250676) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523620431) (lf 1008926171352268890) (lf 8523620431) (lf 8523620431)) (node (lf 141304359002353) (lf 5682263785514463297550) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11208532131) (lf 8926462030) (lf 1153040265822011472) (lf 11208532131)) (node (lf 125907840311491) (lf 1008923970718318646) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 1022421578413490188) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359031) (lf 5903633724897170210836) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 140747555438614) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 7896017206044386557996) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523139599) (lf 9298194943326812946490) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 1022424878559035428) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 1144008871808172037) (lf 1153049058693939232) (lf 1204243)) (node (lf 1387139475112869924) (lf 9371954890327439704108) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 972895731106496662) (lf 1144034160575987790) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 1022435875822960708) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797013) (lf 1008908580172857402) (lf 7969885253729721565240) (lf 10805797013)) (node (lf 103916399665325) (lf 9371927873127721943092) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321745) (lf 1144034160576233562) (lf 6510321745) (lf 6510321745)) (node (lf 3178761) (lf 1153003977508569102) (lf 3178761) (lf 3178761))) (node (node (lf 6641602578041397330052) (lf 1008926172224684122) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 123153356161078) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 1022421578547707918) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 7969822183543728963604) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3408249) (lf 828747000005984282) (lf 1138699)) (node (lf 11879637135) (lf 94566053494828) (lf 11879637135) (lf 11879637135)) (node (lf 101553901350691461298454544) (lf 1144026463994495052) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312604388730732592) (lf 1022418282294476848) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3556941843) (lf 1026919680013271092) (lf 140750106181670) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 918833285130797108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 138546787582030) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 140752723837016) (lf 1040507) (lf 1040507))) (node (node (lf 2214813719) (lf 112159246368844) (lf 140750643232836) (lf 2214813719)) (node (lf 8523341879) (lf 1144013269855305780) (lf 8523341879) (lf 8523341879)) (node (lf 140752589619360) (lf 8855473108646722584676) (lf 140752589619360) (lf 140752589619360)) (node (lf 3293461) (lf 720654011879129102) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 1144034160575987719) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 139646433427510) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 124807187431444) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 6493947550754970746902) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286727) (lf 3375445) (lf 693636812161368086) (lf 286727)) (node (lf 3288670245) (lf 123154362990688) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 8265060181606887161914) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 124804502618132) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3539321) (lf 7969849208440028119066) (lf 1812062219)) (node (lf 12819194023) (lf 7896044227642150830124) (lf 12819194023) (lf 12819194023)) (node (lf 123709085556881) (lf 8855401037858544992332) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347121) (lf 1022435874480783408) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 810731505810817156) (lf 1135006071070359604) (lf 7231952435987167510576) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1026919677798301748) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 6493893502061884063756) (lf 2056411) (lf 2056411))) (node (node (lf 4228128791) (lf 1008918475777507404) (lf 114361826508880) (lf 4228128791)) (node (lf 8523341879) (lf 981886979388424246) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 9298240002412830916708) (lf 843875) (lf 843875)) (node (lf 3424547) (lf 1153018271159943182) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1335443) (lf 3244383) (lf 8560081966206000955414) (lf 1335443)) (node (lf 8560118009301034123428) (lf 1080990363466727526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 8265105217603160948794) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1022407285701640218) (lf 2056363) (lf 2056363))) (node (node (lf 13758734477) (lf 8926117895) (lf 7969822190140798730272) (lf 13758734477)) (node (lf 11216124826914660876304) (lf 9371864818334892130348) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 8486529206778466173004) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 124806918537272) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 119852807667719) (lf 882802290162434096) (lf 3825410069)) (node (lf 8120639543) (lf 7896125296833490157620) (lf 8120639543) (lf 8120639543)) (node (lf 6510321741) (lf 1035945570093285462) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 103363489005580) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 270361) (lf 117656804573262) (lf 1153040265016705092) (lf 270361)) (node (lf 13624713411) (lf 1135019264605519926) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 124807724097604) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 1153029266276384782) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3457383) (lf 1153025968278323222) (lf 319495)) (node (lf 1417261) (lf 139646433427461) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 8855446063959214129210) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 1022424878290599968) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 981879285692973100) (lf 8560181050895361425440) (lf 5436219409)) (node (lf 92484965266054652776169490) (lf 8265123224305089069100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531274456746983444) (lf 1026938369496236110) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16980549813) (lf 15235252316) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959644171) (lf 139646903238710) (lf 7674701319752812838968) (lf 3959644171)) (node (lf 11585104751532957843482) (lf 8265105214304626065460) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 745559) (lf 1026940569861783642) (lf 745559) (lf 745559)) (node (lf 141304291885280) (lf 5682272792713718054926) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1351717) (lf 981902375571374166) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1135024762163740726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 124803965747212) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 6789095454835348815892) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3482023) (lf 7231844337501482516506) (lf 1187973)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 1135009369001230394) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114734831) (lf 124805576359972) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 98965106638900) (lf 1153022670682914852) (lf 10134659219)) (node (lf 103916265447589) (lf 8855473077860397006892) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1035953265466703950) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 1022435875957178438) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684845197) (lf 102262634921989) (lf 1153040264211398712) (lf 12684845197)) (node (lf 16980091067) (lf 9371954894725486215220) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800657) (lf 9298185957018279116896) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 7231817309306648477710) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1080983764853276677) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 125352379449398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388489) (lf 124804099964942) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227973) (lf 972880883537870868) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 846764700942467094) (lf 286739)) (node (lf 7046832169) (lf 1144037459110920199) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 918836586618650682) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 792716004433461270) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3391869) (lf 140747823874074) (lf 10403045515)) (node (lf 855780697633505422) (lf 8486340038001930223660) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1008921229187940496) (lf 8265123241897275113548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132506789224625) (lf 103366441852984) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838921751) (lf 102263507337270) (lf 1153022671488221232) (lf 5838921751)) (node (lf 65425170161703) (lf 1135006070465806388) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410684874907) (lf 8412724221582542372950) (lf 120410684874907) (lf 120410684874907)) (node (lf 208915598884972) (lf 7010438364923710062604) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 516129) (lf 1080976069681348684) (lf 127555966140508) (lf 516129)) (node (lf 4228325409) (lf 1080966172666970166) (lf 4228325409) (lf 4228325409)) (node (lf 1892579) (lf 9372081021903331885156) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 7305739393590442262542) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7231952421693516349462) (lf 1089541)) (node (lf 3959775267) (lf 1144040757645852679) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 963872582892437562) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 1022425977399590938) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 810742494416699399) (lf 936852087324147744) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 1026915279751987244) (lf 16174686377) (lf 16174686377)) (node (lf 5973368853) (lf 9371972922318135263308) (lf 5973368853) (lf 5973368853)) (node (lf 2007267) (lf 140749837197368) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 125353251864630) (lf 972874282710007856) (lf 5973155865)) (node (lf 8120639513) (lf 918833288083767348) (lf 8120639513) (lf 8120639513)) (node (lf 6510305367) (lf 9372026971011221946454) (lf 6510305367) (lf 6510305367)) (node (lf 141304358953151) (lf 1153029266142167052) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15100813457) (lf 123154362794062) (lf 8560226107782356140102) (lf 15100813457)) (node (lf 14161633475) (lf 125351037091894) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 1022405085738827788) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 8560226076996030562318) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3309929) (lf 891795195766030358) (lf 1368199)) (node (lf 26941055082509) (lf 1144052852273938437) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 8486529196882861523002) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 124805307924512) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 1035922481221517356) (lf 8560226086891635212320) (lf 14026940559)) (node (lf 12550824099) (lf 981879284820557868) (lf 12550824099) (lf 12550824099)) (node (lf 5973401623) (lf 1144031961552699470) (lf 5973401623) (lf 5973401623)) (node (lf 8523817079) (lf 17181728956) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 918836587625283642) (lf 1153025970560024632) (lf 12550627475)) (node (lf 105016045559963) (lf 9371909858729212428340) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523538511) (lf 1035947769116541018) (lf 8523538511) (lf 8523538511)) (node (lf 3162371) (lf 846759202847375374) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 1035945571099918422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151012419) (lf 1035947767908483126) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642343) (lf 1022401787338113038) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473723) (lf 846766899831537684) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3424627) (lf 846773497304055834) (lf 1253521)) (node (lf 8707655931444491223180) (lf 94563234922540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 981896874993238092) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089199) (lf 124807187578918) (lf 2089199) (lf 2089199))) (node (node (lf 10403111059) (lf 98964972617780) (lf 7969876235535350530084) (lf 10403111059)) (node (lf 134702591025301) (lf 1080958476622889004) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967257) (lf 1144039658134208590) (lf 8120967257) (lf 8120967257)) (node (lf 66528440164409) (lf 124808529150032) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12684796045) (lf 1135009369605242938) (lf 936853188714823742) (lf 12684796045)) (node (lf 16980091053) (lf 9371972909123995729972) (lf 16980091053) (lf 16980091053)) (node (lf 12986944727638820388896) (lf 9298194964217533874272) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260685) (lf 6493974567954688507918) (lf 3260685) (lf 3260685))) (node (node (lf 10847144904496058220550) (lf 119855693889626) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 126451891093558) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 1022401787740766228) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260743) (lf 1153030366190682132) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 7969714098252183502870) (lf 1335429)) (node (lf 12416524455) (lf 1080989263820882020) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1008908577555464250) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1022424877619511318) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3506557) (lf 846773497706709024) (lf 1155085)) (node (lf 1071961176731336846) (lf 9371783753541599313964) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8855446076609772716176) (lf 981896877006602316) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 1022421581366280248) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657945956486) (lf 112159246352438) (lf 103365904924720) (lf 117657945956486)) (node (lf 93696104730989123407855638) (lf 7896044232040197341236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020317460381850) (lf 9298167937122211463254) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 208915598770268) (lf 720652912367501324) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 4228079631) (lf 112159246712908) (lf 7674737351848366751806) (lf 4228079631)) (node (lf 175926021652512) (lf 112155421147190) (lf 175926021652512) (lf 175926021652512)) (node (lf 59930430971941) (lf 1135033558257041510) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227943) (lf 1153022669206519822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3391845) (lf 1153022669743390742) (lf 565253)) (node (lf 11611234467) (lf 1135039055815114759) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 8412697184591615311930) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 1044959918455324698) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 837764092583575557) (lf 7674701306558673305632) (lf 2214731791)) (node (lf 1466419) (lf 1144008871808450604) (lf 1466419) (lf 1466419)) (node (lf 6241853509) (lf 1080976068808933452) (lf 6241853509) (lf 6241853509)) (node (lf 2023635) (lf 107764756799556) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 131950321729590) (lf 855787295641944120) (lf 14563877015)) (node (lf 12416614552) (lf 981883680853704756) (lf 12416614552) (lf 12416614552)) (node (lf 6510272591) (lf 8412724223781565628506) (lf 6510272591) (lf 6510272591)) (node (lf 1153061709118619838) (lf 140746884349964) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3422855203) (lf 131950321729614) (lf 140750776664134) (lf 3422855203)) (node (lf 6778593349) (lf 138546787237942) (lf 6778593349) (lf 6778593349)) (node (lf 57731273252903) (lf 828739303894351884) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 140747018567694) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204817) (lf 3457387) (lf 972859989058846742) (lf 204817)) (node (lf 97318390292645) (lf 810742494550982700) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 9371972912422530613306) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1022418281489170468) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 94566926450732) (lf 1153040262600785952) (lf 11879587985)) (node (lf 31339638579221) (lf 8855446056262632734764) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 1080983764853276750) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 1044959920871243838) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 981886982408585274) (lf 8560172056890246201400) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 8855419039062914973748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357932333449294) (lf 9298239996915272777818) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 3514795) (lf 7969669057857863204878) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 1135024762902249558) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1144034160575987766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 1022413881966198798) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375425) (lf 846777894947979284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646745) (lf 3252619) (lf 7010591495007622332442) (lf 1646745)) (node (lf 11879669927) (lf 1026915279751790636) (lf 11879669927) (lf 11879669927)) (node (lf 62127843418129) (lf 1080976068271784012) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 1022435873809694758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 981883680853491717) (lf 1153049058962374692) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1144008871808794668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 131949449314382) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988264353848) (lf 124809066020952) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 103364831690892) (lf 1144016568389681159) (lf 936856487249707076) (lf 103364831690892)) (node (lf 516155) (lf 9298239976024551850036) (lf 516155) (lf 516155)) (node (lf 141302345375905) (lf 1135030259722158176) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 7231844330904412749838) (lf 3178773) (lf 3178773))) (node (node (lf 15503532199) (lf 1135026961925505114) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 1135039055815114806) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1022413882368851988) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 140747421220884) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1153012774138593302) (lf 1597575)) (node (lf 15637749925) (lf 1135032459349426276) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 102262635085882) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 124804636835862) (lf 1958059) (lf 1958059))) (node (node (lf 11610988683) (lf 3408255) (lf 846777895753285664) (lf 11610988683)) (node (lf 3288702993) (lf 8265060173910305767468) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 8855446073854818779212) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 972878681226281016) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 117653515976711) (lf 855780692398161968) (lf 2214797335)) (node (lf 3825655861) (lf 837768494790950964) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057755) (lf 1026938370838528086) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975724) (lf 7231952416195958210572) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 188431) (lf 1144026464464650316) (lf 140750239793214) (lf 188431)) (node (lf 1597507) (lf 1026932871938015286) (lf 1597507) (lf 1597507)) (node (lf 13134568224772871192612) (lf 1144046255204139120) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244331) (lf 7305766415188206534670) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1613957) (lf 3539301) (lf 140750106050582) (lf 1613957)) (node (lf 1532075) (lf 1144046255204073479) (lf 1532075) (lf 1532075)) (node (lf 100344827939109294114947084) (lf 9298140900131284402234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 1022418281220735008) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 94566926106668) (lf 7674728328156437577760) (lf 3288473613)) (node (lf 3959873587) (lf 8855401020266358947884) (lf 3959873587) (lf 3959873587)) (node (lf 1531274456747098180) (lf 1144026463994839116) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 1859763) (lf 124808529936464) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 9060679734) (lf 103366441795640) (lf 12416458905)) (node (lf 1531963) (lf 98964100202548) (lf 1531963) (lf 1531963)) (node (lf 794703) (lf 9298167939321234718810) (lf 794703) (lf 794703)) (node (lf 141304359002337) (lf 5903624714399380570126) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11476967587) (lf 9060679758) (lf 140751447752784) (lf 11476967587)) (node (lf 125907840344261) (lf 1026938369496236086) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 1022424876948422668) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 7010438369321756573716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187975) (lf 3375473) (lf 1153049058022850582) (lf 1187975)) (node (lf 97318390243469) (lf 8043591158634331406380) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 9371981919621785370682) (lf 5436465223) (lf 5436465223)) (node (lf 8523735143) (lf 1022425978070679588) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 846773497975144484) (lf 1543675923)) (node (lf 1387139475112869908) (lf 8855464070661142249516) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108004270019068054) (lf 1026943867054456910) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798647) (lf 124807723843652) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797005) (lf 1026922978548154426) (lf 7969930289725995352120) (lf 10805797005)) (node (lf 12685107381) (lf 8412724202890844700724) (lf 12685107381) (lf 12685107381)) (node (lf 6510321697) (lf 9372081016405773746266) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 5903651735997144842254) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 1008926172358901850) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 1135030259721961526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642281) (lf 1022424877082640398) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 828743701471100948) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006739467) (lf 3424633) (lf 8560117997202043240474) (lf 1006739467)) (node (lf 16040468647) (lf 1135001672419295276) (lf 16040468647) (lf 16040468647)) (node (lf 101553901350691461164236816) (lf 8043744298613848326220) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419363537) (lf 103365904982064) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3556974613) (lf 1035926879268028468) (lf 882796792604295206) (lf 3556974613)) (node (lf 9002857885867424645268) (lf 98961281433652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687640) (lf 139646433427534) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007707) (lf 127558583386204) (lf 1007707) (lf 1007707))) (node (node (lf 2214813711) (lf 963882479503720524) (lf 972886383780364358) (lf 2214813711)) (node (lf 1040447) (lf 9372080995515052818484) (lf 1040447) (lf 1040447)) (node (lf 140752589553824) (lf 1035953266674679908) (lf 140752589553824) (lf 140752589553824)) (node (lf 3326229) (lf 8560009904213916385294) (lf 3326229) (lf 3326229))) (node (node (lf 2751782949) (lf 1144034161180262490) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1144052852273938486) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 1022424877485293588) (lf 892971) (lf 892971)) (node (lf 3211601) (lf 6789095455934860443670) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155659) (lf 3391829) (lf 1153006177068728342) (lf 155659)) (node (lf 3825541157) (lf 1135030260326170720) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 8412634134196832010298) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1044959918052671508) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 3187075) (lf 855768597770256410) (lf 9597722763)) (node (lf 12819193999) (lf 8043618180232095678508) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 963882478497087564) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 124806381666352) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1135006071204577332) (lf 7674674293757002055728) (lf 1237015)) (node (lf 65424767508519) (lf 1035926877187260468) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241869907) (lf 981902374564741206) (lf 6241869907) (lf 6241869907)) (node (lf 2056379) (lf 6789068428839538032652) (lf 2056379) (lf 2056379))) (node (node (lf 270359) (lf 1026932874152804428) (lf 140751448539216) (lf 270359)) (node (lf 17114325179) (lf 1008908577555300406) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 9372026978707803340900) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 846777894545326094) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1153018271696814102) (lf 1597587)) (node (lf 1400875) (lf 126452897874022) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 8412679170193105797178) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 1022413882771505178) (lf 1663147) (lf 1663147))) (node (node (lf 7527046280383705464964) (lf 138547525812229) (lf 828750298540867616) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 963864884029276204) (lf 11879686313) (lf 11879686313)) (node (lf 14698569875) (lf 8855464088253328293964) (lf 14698569875) (lf 14698569875)) (node (lf 13651140118577370775602) (lf 101163324899384) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5972893717) (lf 119855827861558) (lf 1153029268558086192) (lf 5972893717)) (node (lf 3825639449) (lf 8043699249423435006004) (lf 3825639449) (lf 3825639449)) (node (lf 8389402717) (lf 9298194958719975735382) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 140750105968652) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 119852807864325) (lf 140750642446404) (lf 270353)) (node (lf 14161584323) (lf 1144026463994478646) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1022395190134030348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 891790797719519246) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3178857) (lf 7969876227838769135638) (lf 581639)) (node (lf 26941055131685) (lf 139646903238776) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1008908579166224442) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 1022425977802244128) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 1008900883591462956) (lf 1153030366995988512) (lf 9731956877)) (node (lf 12550840499) (lf 8412697176895033917484) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1080981565829988430) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 127555966140515) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 139646432886791) (lf 7969849224932702535736) (lf 6107389979)) (node (lf 11585104749883086422042) (lf 8855401024664405458996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523571279) (lf 9298185953719744233562) (lf 8523571279) (lf 8523571279)) (node (lf 1157564759124345056) (lf 5903633721598635327502) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 55528894308389) (lf 1008923973201428566) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 1144031961552699446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 1044959917515800588) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 7010456383720266088468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3539313) (lf 720660608948895770) (lf 1253509)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 1144016568390189114) (lf 5302181903) (lf 5302181903)) (node (lf 1974511) (lf 1044959919126413348) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 837768495663366196) (lf 882808892064038948) (lf 10403094675)) (node (lf 103916265447573) (lf 1035922480349102124) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288983) (lf 1080989262411497550) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 124807858061382) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747853) (lf 102263507845178) (lf 1044936275599786040) (lf 10805747853)) (node (lf 12685058221) (lf 8855464075059188760628) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800609) (lf 9371972933313251541088) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 7969687072256372719630) (lf 3178765) (lf 3178765))) (node (node (lf 56628540153895) (lf 1080983766262743130) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 1135032458745249846) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 1044959917650018318) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293509) (lf 103364025876500) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7010483406417541988374) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1144037459715145824) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 9298077849736501100602) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1022418280549646358) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3416479) (lf 1153049058291286042) (lf 13624270987)) (node (lf 1071961176731369638) (lf 8855274919476792344620) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1080978823225868432) (lf 8412697194487219961932) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419117745) (lf 124807187726392) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 84023517546404981246148614) (lf 102258474139655) (lf 855787295105073200) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 1144013269854765108) (lf 65424633159703) (lf 65424633159703)) (node (lf 137453652033738) (lf 8486511197877514797142) (lf 137453652033738) (lf 137453652033738)) (node (lf 208915598884956) (lf 6789095450437302304780) (lf 208915598884956) (lf 208915598884956))) (node (node (lf 1812127759) (lf 1080976069815566412) (lf 17181409372) (lf 1812127759)) (node (lf 4228259873) (lf 102262634922038) (lf 4228259873) (lf 4228259873)) (node (lf 1859779) (lf 1080990362460094566) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 7674674275065304383502) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3514795) (lf 7305739397988488773654) (lf 106501)) (node (lf 3959775243) (lf 131950321795184) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 9298122885732774887482) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533805) (lf 1022431474957811738) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174434898054) (lf 810742499986800684) (lf 972880884343177248) (lf 79174434898054)) (node (lf 16174686353) (lf 1080958476085739564) (lf 16174686353) (lf 16174686353)) (node (lf 6241804357) (lf 8855473095452583051340) (lf 6241804357) (lf 6241804357)) (node (lf 2007251) (lf 140752723574840) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 125353386082358) (lf 1153040263674527792) (lf 10268893333)) (node (lf 94300641405253634983526424) (lf 9298077846437966217268) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510305359) (lf 1135024762164019286) (lf 6510305359) (lf 6510305359)) (node (lf 141304358887615) (lf 1153035863212032012) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123156108083344) (lf 126450682937351) (lf 1153035867104346182) (lf 123156108083344)) (node (lf 8338874188302428700867) (lf 126450682937398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1022407284762116108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277107) (lf 1153035863346249742) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1630343) (lf 3342697) (lf 1153030366324899862) (lf 1630343)) (node (lf 11068532859376786292772) (lf 1144052852743716988) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 936861435992506508) (lf 8855464078357723643962) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484301) (lf 1044959918857977888) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 1035922481355735084) (lf 1153035864554209312) (lf 10805715085)) (node (lf 12550824083) (lf 9298140892434703007788) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1008926169741606990) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 17181925564) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 102263641718842) (lf 7674728341350577111096) (lf 14698111123)) (node (lf 105015911276699) (lf 8265123228703135580212) (lf 105015911276699) (lf 105015911276699)) (node (lf 712783) (lf 9298194960918998990938) (lf 712783) (lf 712783)) (node (lf 3227907) (lf 7010438366023221690382) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 1080981567373705302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 1080983764853276726) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 1022405085873045518) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506491) (lf 1153012774004375572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3473779) (lf 792718202986954778) (lf 1384593)) (node (lf 8707709976289488486540) (lf 963864884029079596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 1008918473160114252) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1022424878693253158) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 963869282075574277) (lf 1153029267752779812) (lf 12013723795)) (node (lf 103915996881045) (lf 9298239971626505338924) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 126451891093582) (lf 8120901705) (lf 8120901705)) (node (lf 66527500640313) (lf 1044959922079203408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 846764701211852940) (lf 1135009369739460666) (lf 972881985733853246) (lf 846764701211852940)) (node (lf 1135011022429913260) (lf 8855473082258443518004) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345441489) (lf 9371981940512506298464) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326221) (lf 6789122473134578204686) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120682653817520134) (lf 119855828107354) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1135033558256894006) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 1022405086275698708) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293511) (lf 936830092528189460) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 720658409925640214) (lf 1138823)) (node (lf 15637749927) (lf 1080989263955099748) (lf 15637749927) (lf 15637749927)) (node (lf 5302214723) (lf 1026922976333381690) (lf 5302214723) (lf 5302214723)) (node (lf 1941675) (lf 1022425977131155478) (lf 1941675) (lf 1941675))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 7674638256163890004000) (lf 9887652990688889487364)) (node (lf 1071961176328683662) (lf 918828887218683948) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728595) (lf 9298140910026889052236) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 855785092525047864) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117657878806662) (lf 8926117942) (lf 1044938479454978096) (lf 117657878806662)) (node (lf 93696104730989123407757334) (lf 8043618184630142189620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020317460381850) (lf 9371954913417183887446) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719085) (lf 8560009903114404757516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 1135019265209892940) (lf 1153035866567475262) (lf 221199)) (node (lf 175926021586976) (lf 963882476215304246) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731139018789) (lf 1144040757646000230) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 855787292823371790) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3424613) (lf 855787293360242710) (lf 1155205)) (node (lf 12550774955) (lf 1135039056553410672) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 8486484160886587736122) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 1022407286104293408) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 837764097616855084) (lf 855771896305139744) (lf 3288473615)) (node (lf 3691421747) (lf 8043744281021662281772) (lf 3691421747) (lf 3691421747)) (node (lf 6241853461) (lf 9298239989218691383372) (lf 6241853461) (lf 6241853461)) (node (lf 2023603) (lf 124807724630084) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 131950455947318) (lf 882808893406216248) (lf 10805780629)) (node (lf 101716906541208) (lf 1008905279020580916) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523620439) (lf 8486511200076538052698) (lf 8523620439) (lf 8523620439)) (node (lf 1153061709118554302) (lf 1153049057351761932) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3422871587) (lf 131948912164871) (lf 1153049061244076102) (lf 3422871587)) (node (lf 6778626117) (lf 139646433083446) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798918) (lf 1022418279878557708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 1153049057485979662) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335889) (lf 3506539) (lf 8560262110191096102934) (lf 335889)) (node (lf 103915728511147) (lf 6862999537914772619308) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027648652) (lf 8855473085556978401338) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211047) (lf 103365099675684) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 1135001673023848492) (lf 1044923081460252704) (lf 14027071633)) (node (lf 29140480991253) (lf 1008900882584829996) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 119854821228622) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 1022425980218163268) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 1008908577555300357) (lf 1153029269094957112) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 981883682867068980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 9372026973210245202010) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 675618015605342222) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 1144031961552699399) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848774) (lf 1026943867054456886) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 1022418280012775438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 7010591491709087449108) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646761) (lf 3309943) (lf 7674674281662374150170) (lf 1646761)) (node (lf 12819243179) (lf 1035922479140749356) (lf 12819243179) (lf 12819243179)) (node (lf 101553310987325458780586000) (lf 112158239735884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992432) (lf 124805710577702) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 981883683739484212) (lf 1153018272770555942) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 9372080991117006307372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 1135039055815114830) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693419987324829752) (lf 1044959922616074328) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 103364428988556) (lf 1144016568994218042) (lf 972885284268736580) (lf 103364428988556)) (node (lf 8523341883) (lf 9372026952319524274228) (lf 8523341883) (lf 8523341883)) (node (lf 140752589619408) (lf 1144037459111116896) (lf 140752589619408) (lf 140752589619408)) (node (lf 3195157) (lf 7674566188674247294990) (lf 3195157) (lf 3195157))) (node (node (lf 15503515811) (lf 1144034160575987717) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 1144046255204073526) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 1022418280415428628) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 1153049057888632852) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 6789194535126662774806) (lf 1204363)) (node (lf 12416589993) (lf 1135032459483644004) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1135009369000886330) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 1044959918186889238) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 3441023) (lf 7010591498306157215776) (lf 13758472331)) (node (lf 7583703085) (lf 8855355984270085161004) (lf 7583703085) (lf 7583703085)) (node (lf 14698602707) (lf 1008918474770874444) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1022435875017654328) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 117656804573238) (lf 8560145030894435418160) (lf 3825410071)) (node (lf 66524279136309) (lf 9297996781644673400884) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869901) (lf 9298185951520720978006) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131196) (lf 7674674273965792755724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 516119) (lf 1144026463994478599) (lf 8560181070686570725444) (lf 516119)) (node (lf 4765294659) (lf 1035940071326974006) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 9372081028500401651824) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 7674701296663068655630) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3359079) (lf 7674701301061115166742) (lf 1105927)) (node (lf 1400971) (lf 1144046255808168048) (lf 1400971) (lf 1400971)) (node (lf 100344827939107644646129676) (lf 9371927876426256826426) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 103364831240224) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 94567060324396) (lf 882793494069411872) (lf 5435957261)) (node (lf 3691405347) (lf 963864886311043116) (lf 3691405347) (lf 3691405347)) (node (lf 1531274456747098132) (lf 9372081008709192351820) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1728691) (lf 118759873077336) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 138547391594550) (lf 1044938479991849016) (lf 14563942553)) (node (lf 32439015923739) (lf 1135006070466002996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1040481) (lf 9371954915616207143002) (lf 1040481) (lf 1040481)) (node (lf 141304358904033) (lf 6789068429939049660430) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12013838499) (lf 138547525812302) (lf 140751984623704) (lf 12013838499)) (node (lf 918844288368394372) (lf 1035945568885194806) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1022425976460066828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 7969669061156398088212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253511) (lf 3408241) (lf 6493974574551758274586) (lf 1253511)) (node (lf 130304007577765) (lf 8264952087519248678956) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 1080966173204283450) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1022431475628900388) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 1144008871808172039) (lf 846777896021721124) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1026915281094344748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 123153356161102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 1044959921273897028) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894363) (lf 1080966172666970117) (lf 936849883737489464) (lf 12684894363)) (node (lf 139100906021045) (lf 8855446060660679245876) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288977) (lf 8486529217773582450784) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 6493947546356924235790) (lf 3227913) (lf 3227913))) (node (node (lf 8412526037914533249156) (lf 1026940570734198874) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 1144037459110920246) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807456308923179341512744) (lf 1022425976594284558) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522881) (lf 1153022669609173012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 1153022670011826202) (lf 1812045835)) (node (lf 12819243151) (lf 1144008871808253996) (lf 12819243151) (lf 12819243151)) (node (lf 123709085556937) (lf 8265105227498765598796) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 124807187660848) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836929063844724740) (lf 1035926879402246196) (lf 1153040263003439142) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 963869282075590708) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311374549144) (lf 1144052852273938510) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007675) (lf 17180680284) (lf 1007675) (lf 1007675))) (node (node (lf 4228128795) (lf 981896874993221637) (lf 108864268369990) (lf 4228128795)) (node (lf 4228341815) (lf 918836583665713206) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214162190496) (lf 9298194966416557129828) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162391) (lf 1153009475066789902) (lf 3162391) (lf 3162391))) (node (node (lf 3288670247) (lf 1026943869403299936) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 918836583800078394) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 1022425976996937748) (lf 909411) (lf 909411)) (node (lf 3244369) (lf 7010456384819777716246) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p38531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x342c29a8cdaa5cb14dc29d8cc0a5c74b8c28c851f19414b8e69e8525192d4b862448078a5bf0ae415e8b0ca5bb0c5444f87bf90fe1efa436c87f10da1a9a3d9c88f0f651dc64438770a5b70e2414752c5a5b64b1468452db8a86153466c52d98ffa1da64448768a5af04fc96ac0d500f14b4e06b8078a5a3028413749e1876212f24efc9e113be01e2662c5430a8e3312967c05b039a4b363c4875ca597016c23e92c98ebe21d43ff478b90ea1e2a8e5d1cb07254b1e0a08078a58b151c66552c384560d12960c66705254afe10281ca8e171c1428985110c361c2a95ed2a90a2a18a425384a504724ae611a802aa563035c0d780750925214e1b08852a5330b3c166925ca4cf1c0c3369266a4e71f443f0882286331b7c18c4b69845608b40e54b2d81aa06ba428d2990e65145e28b92731639145e28b8b790c9e2cb442884131679214628b8b790ca2298c115864916d2160c3278b2d0c862dcc37f862b167a196c236860d10a2226c41987f310ba19e41db859d049a10ea915c0d900f1146e3f087d08a2f145c5bd851b257e4ae45ab451ba456298c28b8b7b0ca62cb4295864d0a364af495852bf8a8e2cf295ecb69165a240c25283c525770edc8d3484590ca211228bd22b14c6194c596851b0c26183c39886b5257a2c2c15e929116921b2c39b83710dfe18ac30a871323d6222c24e889b16ae1f1c95d8516a57b185430985230a1e2d5a915c6ff0c564a243e3922aa4631bfc1c09230a45708ac9598b0a8a37146c5bd922b2563152c5ab489991321f1c395c6fb0e561a841a0522b8a362dec95c849f0aa22d2228dc51b16f21cf432792b124562d8228dd273163a146c5ab8b0b0dfe18ac30a8613057a0dfc386888b1136144c3e392bb82860d0a95cc6150c26143a95bc49111154ad614c828e8e171ad439c451ba4e62c7428d92b116f21c2c40cc88b11361f1c40c91f0a5671bfc1b99230a3e31bfc1ba8147255a0d0c30591f08e171bfc315870aa5631cf439d864f0ca21c6c5b08b73165a298c239829f230a4454957c0d9092a494e03b82b28a37494c5b0851d0a362de43278b2ca4a749cc58e86ff0c561cf45bc8523165a194c9298a63111608ac44d87c7255b0dd48e652ab86ca1c1c39152a98c3e1aec28a4319821a0c62953c3cf0b6d4a9606580aea54717ac950c21f06754a7e1db843ea53b102403c51c38e0e090c1ab91c7059a0b3c93047618ec2016a121c7070c4e090412191c2a5371c1c1c387368eb31d643cf52998d6e0d4a42ac8550c194a5e3328730a52b199c314522da45a1c82949c6f90e194a463728730a4bf1c1c35f82cd059e497c28b488d8e0e2234288528f8e0e055428985110c4e223635f83588ea71d4c446528d88da19e2945c48308a54a263ac888b0e194a1e11e8628a50b050c941c707047a0e1c33687390d6e0d62940c707047a0e1c33683530d6e1ce293fc23d06c249f632980a504dd49ee44d8818a4f3199439b5277872e20b6446888f0fad1d563aa882c89fb03b408b44f989f201d427e5273a4e649d65a4854f167949ce383923516ae127c939861b02aa145a939d22716f61b94938c707070e1ce2270c1f3052d136e27086b509b549be91b926d8df61b5432e872aa4d718ec38a52698e761cca933c3870e65499610b82110b51498e3ac88510c1920863aa88209037223c40d52618852497a0abc09302ae497e213802aa4bb1094210802aa4b71b041d6c093075a03d40155259853e19da92bc5c70b71210e421889ea4ab163c2c8802aa4a7193c3868b788fef21943fb52518c9e1c8a927c677249b2234447885ea497472442e52498ca6482a923c659248b1bec3955243853e19e2920c64b0c5148fe2c586c30c9216a291ec23d052548ee2c5864d241548e6052826ca46f488c44c484390fe210a19ac3350c1948d62a48b3ca46702941385231857a0d02917c135022148b6357850ea4571494596522996f6489e2a98b3ca44b2064911c89b111548860728104a43f016c3e2876190b61d8290ec3a307bd486e01e808b088e029a17ec03b042206ec0ef42f385e61ac417e40eb893e1442074c0eb01d21b0290cc2c706a5485e1ff848ea42b1adc35f84d8a42700e409c8078a42306ec0ee520fa41618a43828158a41b0ff41ff844ca4171c1c11b8628a413013410a8078a40f19b41c452058466194c901c4230c514806027840300f147fe86d8673219d47f613082b2a3f7056c0af82fa8f1322243c44015809a00528fbc21123ed47e609e81aea3ef01340dd81f8802b07e400a8078a3eb016c1e8875b0fd3221c3f451f388fe01e28f8c6a50a1547be38086490d861c7a8f6c40d00f147ae8f3871323d3222c3ac87c710d20d0430386a6a3cf17dc2fe86a706824796436887f0f95478e03684fa90af1fe4306875510ad124644d87c68917122c0388490a3af160c31c91d6a3c30c741ca45a78b16169a8efc705084614523efc7010c9e108c39286af0a291d5e3ab87dea3bb051c1a451db8c7a1c328ecc89d0f93223c3e451d7839216728eac3450bfa1c328e9c4090be1214e11b8354866b223c4294333866a01cc19951d18c761c328e7c3290de9473637e81470689472e3ea91c991362262388c63d0e21471e28a86bf06ad471629284bca387145425284a7005517ae0368073056517a62f480770bd5) (ReplayFast.packedGroup 6 0x17c29b1c35d06ad4d863ae879903d54d7e1498295047607e29aec23d06a54d6e2e491d58c6e47529acd2250e2547161db84e7093247129abc10f0efe1d429aac6c30b4d4d4e04692a4a6a30234057534f8c2a1c729a6c66d25214d2e3368736a6931b0c324871ca687166497cc4bd101a20ea97ac52924d54b0e29e8bb0a57f088403c52bd8c9e1c72953c61b0e6149a67bf81851eb548ce10c81e2a45b08842f651fd8aa62ec28f5c0ed0221479e27686f0a3bb127c28751d5876e16628e3c6350e252da65e0854f1761226e11085f0911f1d343a8488989d21bc2443c0472685026e017809a90ff1be497a487d8e0a4af243bc21b066d21d637c91ea8bf317e48f348738df24752438c6db254d21be382922c90a31c0c42848698e0e471a432c6ff23b9218e2c292f890b7087c444485980662da242ac6ff2585213e01992be8e231be4388484d8ca648ca270c23b09c1212e3819268907f03448fe43458dfe0d122ccc5830b3103fe01880fe8b6f16142db41cd806607320e7c033039d072e01981ca877300d41dc4097805e025a04cc02f0131043e021810e815b010405641ed808a07b20f7c04503dd07ae02281ea83e301140f843d3808e0f4a1eac04707a90f4602383d087af011c1eb45b98b0a16e23d0c88f0f41201e4478806906b223c41a478391361e0a3b1c89b0ec520be44d883e8f77226c3dd400f90b6003a3cbc85b0f2d1e3642d878c8edb216c3b6480190b6212a3f6c85b10011fae42d87ec8e9f21d43a747e590ea1f923cac8750f291f8643a87ea8f831f843e047b98fc21ee23d3c7e10f4d0e8641783a0901b20bc40647f9905e1fe241bc86510a9209e4328862837321fc0dc481790fe21f23dac87f0f69202643f8808900721fc41b47d38fa6213a3f8c7d3102d1f8e3e988028f5f1f4c3f846e1904e1b823d6c82710991e7641387ac8f33209c3cc478f904e1e3a118c88704611d36443874c8f23221c3c846e190ee1b82353c8730d4d1e6e43886a68f0b21bc353478390d21a9a306c8590c190e863f183a0858b1ebc16242318f3608c23b2c79d046106e63c281b88ec71e0c0dc405b8eca016a3aec76300b51d6e3ae805a8ea31d6c02d400f8ea2003a3a7c74f001d4d1e1db8637087e025413881c50b39495e32b858524ad0d0637f834086931bfc1a443438dfe0d0a1a3c6ff068d1c4e37c8712a3a31be48e8450b8dfa142a2cdc5830b3516762c1859ca66b013c99a408f8092023a1d7c58f075d48be025922ea6031c0c98052a580924a9297fc58d25fd488e322922290a71c1c42952798e0649e294bc703252d4a6e336929aa5231c0c94852658b164992910c03924414876027921c89fb012c27e52518e024942075c70501d548663839218a423084490841f9809a07e21f0c04f07c10f9602783e487bf013c1ef43dd809e0f721f1c04f07c51cd638187348e671c0c39947378e061cda398c7030e611ce6381873883bb00ec0ee45138e0a144a288c7050a210d6638383588a1f1c1428745158e0a1452390c7010e41070e2c881c28b8716342e141138096044a08bc04b022d04560258114815f012405740a7806e029a082c0390209044602581108b53162c2d445ad8b1616b22e0c58d0b8116fe2c685be8b7b16342de41db8076076a0f1c03b03c5077e01d81de83c300ec0f043c1807a0f021dfc03d077d0f1601e83c4878700f41e143c7807a0f1a1a9c70706a50d56383835486af1c1c1ab51db8df2476a2d5c58b0b5516be2c585ae8e4b1c0439247238e021c8a38fc7010e3d1c76380871ca66f012499b53318df24cc2995c6f926554c263239308a5531c1495453458352426a3a6c74d001d4d0e1f592f6a683016c07f87770eb94cfe7db817d211d4cf61928bee87570f842c783ab0d81128625084a300554cee85991410722446299cc17902e602240535337819a023a99ac3a907bd023e04780aea66701240268290a6631bf437f8c3ca65f154c2a88ccaa65b18e40e4824ea6571bf437d8d5ca64f013c26d5311a64e4c42994c23706c2057413753278a7614c466c531199c2151c69e43af8802101c1d750659eea40440c79064a0cf419c80b818f1ef51f463e887e126214a2637c9288a64b4724419470d8df21c323e3c52b12951d663ac87c6a64718d42c186f910661ec4445859d05be12ec38953218c6a4a4a98fc5c505321a4a98ec7b70f4b21943d2531b86f622c298cd0eb1fd20b648a05223806e00f42418456913300e401d8dfb1cb20b64747470f8df21c3a12bc2570c511c36386922311314c5e1be926ea5134a243e3526f8df249bc386531583ca0a3a987c1c9261d4c4e15c82daa623228c936530f8c72160c15b831d0b364c3616d8839907221943db530b84564aca984c03700760aac119826ca60f20dc43f87a2a60b0adc18e8312a607187434b51e5a3ca1a9a977d2ef00b5026e02d92ef01354c063328732a5ff198c2df52fd89221f5297dc86510714be632e85b68ebf21d43af805aa5ef11ec964d2c900b54b3602d92cd03954bd631a858305f207142cd870d25e720dc43f8890a5ab04cc03c477f910e1dfa444c13d25a921ae447886b0d4d1dde4448776a5e3016c04b92ef8ed21d72976c52b19194bae975852d0a5e14c466652eba5d6338c2a08d16a5d7150c2a38cc2a5d3333c2a68d00a5cf)) (q (ReplayFast.packedGroup 6 0x2282a72c1d90c9a09aa41ac83510bd538ea38889ea9c31744a6fc59b29b61bcaa6ec5d10b31536e41a887aa73b4e744405423a5f6508aa6cc13f29af035c0d754d5904e19da9eac23727a9534e0e2826aa9a30554a67c49f23bd4fb632693eca99b492c33a54cb8a4e1c4aa64d4c90a32149c56754c9958a148456c40f181e203bc360548d847607dc335828e88af04d4a46444f88ae185422754c7859a09041ab54c5842a0cdaa54c02f017e1d42a4fc6170c4e114a174c2e90209167e20486450b3d5086325864528414d1636385ae8f031ebc3c052cf8cd21ce23cec75d0f3a0a920e6c045006606c496781ed0f221e1c3a885d3039947d6a54934d274e19bc2ab934523ea06a4a4f90cf23fe157c86a94bda97a17c2a4fd34d295206a48fa866f293e01b406681152975527e2ab8492a3eb4d14a5491f50352433c8ff855f081e43528fac3e700ee01d49a282a3054252a420583ff080a14f419c949f0722435486390c1298a04b4023839f006a47d2a4fd49f2151531686a84cb218d530e03b945aa97752ec7bf54c183524352a5fc077297b01cc27d54bb833a406a9a2d4a9269a4d14a5c81a91efe065c0ce906909fa406aa5cc66d04fe1cda9a2d4a9268952d609f81aea95352a4a5a934d0aae13e2a5bc76b013152d6a5a855f0ab646faa5ad1bb0ab246f2a59c60f0c36114aa58c5eb035d52be3299412a95b01d40d754ab8b8e3492a54c557294f19bc95854a58922528e3ea8394a59f00cc2e785c7259d528603b806f0925527e2b09164a49f18bc927549d87de1d7aa4dd1e1105a52663179292a92f209c3ed54958c2a189c13554938ca252463628724a843088ca10459f8b3e0f02a3bc79103d9031e063947681e703cc360548f837e077a2d1c5a303bd001e07f8007012d523626a8112a91716941e1477b8f1e1deaa44c07d0159521e04380c7015d1cae8e484910e5552163eb87d50f92472439554838dfe1a7441b87cd11421caa34ec69d0d46476692291d90681520610c81dea49f493c389547f84360772a3ec2b7063a0b6aa3dc5270e1d4a7601e929ca8f30fdc2b580c325ed51de04380a6a8eb149c2908d36a8e7127c26e4807900e21eaa38c8170de551be36686f3110221e497d91c90b3251b62fa9244a8d71bf437d8d5aa8d31b4c3688bc4a8cf1e0c43c5465857a21d2a31d2f30b31518609c82faa8bf3b9473a85b51ded5176037806d0675218e09983389087128426e46d58daa49b44218862a8b701d419c54598daa49b49b49457902e227aa2ac1b10395514e12e81dca8a30f0c226544fa68e3582a26c23706a9512e3588356a89304c408a54478f6a0b72a22c61706ad50d61bc9434a88711ac6425441847a5012a1fc387047a499c35b8358a87b18dca06543b85720d0aa1cc415087d50de0a18356a86b043436f942a90a30e1c4285433847a0d52a18c6e324cd50be0768112a85b08f41ac542b863a50a615b8314a84f08dc1b08352a84b306c2358c0aa84707142cd5421881e17caa0fc1c90b35507615b886ca83717f43895419846609baa0bc233052550562c586c70d81504e1198628a823051c1a3540f83920b6a938c66d24e150361db859ca817076417d540986ba501e16393b2a80b0d7490c5403965611ac59d540186c208dc329920b0d7a0d5a9ffc3250de94ff63e086a6a7f716349fcc6e70d814fde36385a6a7eb021c01553f38db21b4c6ce53df857a4f7a9f8c6df0da634a29f7c12f02214fb60ec85a8a7d71b9c2df53e98b0a1b7443653e78b8a16fa9f2c78311154f8e03b80730a054f860f28318a7bf0adc58d53dd8c4e09ba9edc2bd06854dbe09a8114a5871ee435351fd8b8a16a2428c66d047a21425b4d36f16d24b0c39e91fca4b71cbc396925b24154f6609f850300e206ba9ebc13d06714f560ec884c91071d54441539b80da12529c0c2c705ed2ec65e08ba18dca1ce25b4cbf516d24e045d88ba10aa62fda5d0c6af0a22050c287861b0c4e104430a93a9174214ac31d87131116124444987f725f61aa439c837102aa2e349c68855057229e458486c706ce4d1c5f1536786c24d9a5b4cbf5270247f49cd852b17424ea424f8b68a7371c3c445849116d21c1424f80eb0dca143c0a193d10c36187c39c86c1056a0d3c9cd53d3826204429e8c371279f19b439c53cd83b219342d753cb80da140a2fdc5fb0e254f261af8724a78f05548e153c588464e829e1c15523bd4f0632893bf86da1c929dec8170f954eee24c84bca7730d341c453b7846e0d4a9dac2c70d814ece11e835688f34b2423c53b1812a10fa9d7c89d0ea61c4a9d6c23724314eae0e8826aa753108c28753a78dc619a439853a587064e8e1c4919aa743194c0528452a73f1f843ff539da5f616629cdc34317194e6627286f0a72f48dc94953958cd616f29c9c80d11294e4615c938ca71f0e8c1ee538da5264e2e95b8342a71318dc27384990a4a0edc25e8439270f1fdc4055385842e17ca9c1c17b20894e065d88549179d4b0e9618bd8a6ff0d941c4537d88d60edc8d0537b90e21bc49bcc82f10f10ef632583bd0b4d4dde435889ca6eb0c6c17a537390421e6a9aac64926a94dbe9b791fda3fa2fda9b7d36f16d14dc63a9887aa6df4a4430d8bb10a9247745e7536d826604429b5c1410a054da62e486f2a6cf08dc1ab53658446) (q (ReplayFast.packedGroup 6 0x3143a8565f881613fab2ec64f0e495836204960cacb7010c090875eacb3076c9fb81dcacaf01dc0388667056559560669350aca716940ef56518c8e1a52b27c60f0c3a09aa8f6c22123d9593604980910c51592e164802aac9318ec20a852308714b4e09892d2ac8f1b9498053b58e0e4ed2b22d3672416590e0a8814d24a94eee29593baac83104c21c563f89da149c37a869f097958f614f91db249b493433c563b8b1e163435d86b309b258e61ff83deac6f58dc66685491a1558de2a7854519b50a56381866d0e621acc314428d852a187414656358b0a195c93156339b165576324955ca84f509c32886b10e4958c690c86c52c5f185c392562d913a58ae3e493daac534bec2ce55eb81924d429bdc6db09d24dea94ec64504421a3494e844c801757ac22e800aac4f1d84b12c81309e503d63b495f681e703d40795623886a587e03e961eac4301cc03781aeac3f02cc04c561d8c9616a212cc2590c5157d622e95f4ac3700d41f88760ac330b4c19956178f5e016ab0ac40508920efab09c42d01315846337848aac1f007c0574273819a02ba134c2690c2e09ca3c0c10f0f020f52b06c5a50bdd582e1ff83dcac13050419c560788120f0ab02c0c9015d554e0ed955303bd580e0a09601881e13faaffc40307b957f63f483d5098e04521cec027073a044c26383d0abf70e8c1fe83beabf302fc2198098abef01fc04c400b8ffe1ff43f08769001657d61f583d0abe703c408955f181ca044aaf7c2230675140620585710a01002e0058098a93b011ca4e55ed8026006403c42eb8022005c03c42e185d60b8436055eb87d6117423b40078ed2001aaf4c4370131579e03680710a0557961d283c085db088c2f742e3820a0b8c17686c0a9171024a4542cd84220b32af1c135285d578601b80cf00f1577e205856f09291cae1bb822b0e55524e36c837b063a472c92252ed86d2524a971d5df25c6149c97655df8a424b8a045c0d3088a022c05355dd81be0b6407f55db80da01d42498645091957660d895d7808a4d82aeac79903dd574e03980770786009c08255d1805200941e180750209573e076922ea3c701c48f155cd83fa06c40e755cb8446086c2d455c98c8a11529c7c3fd271d47b606c91ec9bff1b1436181de9be737cc2da8dfeab8f133c70f4e7f9cfe0e4474755c5811a4952ae1c049052d57065ef837318954dde24d93769bc302d46f055bf8ce639229dfc6510d5a4efaadec06300be140aaddca1324da288aadcc27f1bb956de0a095b58816140aad9c58d2b660edc65a8cb18b8e32c2ad9c5d10b920edc65755a5ab4a3b7c1f88eeeab631a2c2f455af807600dc13855ad80fe025aad5c58b0b225202ad4c13b0a0552ae2c5858d1a5252ac68e54618666518419c55a7806a00cc72d55a587f20fd476c52cd83624b32ad1d45724d91dde05d80c31b81001e3bb8006ab4300c401a8dfcab3f19cc3ce559d9bfe133c6f5559b80ea01dc19d4d238b16163468c8d250ba2348aa66c62d299955562659554ab330fac3ad5597864a2c0aab5c58b0b2255aaacad5951abe17446b455958b9217346b0559389221ec2ac8c5971c89563e35986bb0b1a163c1ef84deab1b3c0c77d86ef1d5d562e20785eeaafb5624726957d1c955626ac4856b0ad23bd2ac4ceed0ace3baaac3c58b0b2208740ef53438c6e0edc9a155859dc212e477d55838b16163c1e15581880a0f02abfc3051c1555f62b28e48aacf00e4ab3557b9cce381c16c8eaaaaf31f241a155779d560e4474455759c9a3a941c88e86aae70bf4147557181a61232ab7c7910ea155b62a98cc2aad7086c0ef52e98e4e4bac9744e8b9ca23abc1c88e8aaad30aac349556781ce022492a55658e764a5aab1c40d0d1a558606c8492aabf0db4aaec6c30e49556e0a9814f005555661b9930b25fa0e5aaabc6590d9a49129f6c6c727d955561fb855f08ba0f449cf8476aaa719342d3555187460f0aaa7c40109fd55360788110aa9708540fc5221825e4882166c1bb03b50906166824106a5552632583bb0b5d551e32982708cff1a1c33f8628aa8b108c289525f8d7e497aa80c3b72a01550e36c9244aa831ceca86553f90f21bd234dc1c925851a6634d860f0d3154f632284830d2154ee2c28870aa734aa431455378262044aa9ad1db249a4962a99c71326e21bc2a98c5b70de20f2427284d8839b08240e65097a12e42d41c590a2a6f7196c2c285cd26f554be44988270ce954b627284dca4bf1454214925eaa57127c26c55298ba21bc2a93c51b11464912a92c73b0e3d537e31c83290392537aa91c37b248954862e3865724b11ea610680bd012e0a943b487a8aa3f536c378551d89364b0aa8dd2450c060d02a8cc7b5102e21b416e84ad0de9545e3799515902e2182a89c29f049d54461949312aa1f1b9c2de52598c66496219fc607067e21aaa86c6652521542e37784bcaa13515c922550786520ae4435887b0de54b0ea3e82b72585541697d881eaa0753fc21f55018b3210e4a7fc7f9107553f610e81e2a9f710241e354f9856e1e0aa7bc741257953d632c8377290553ce26e87bf020e0c52a78c4690cf553be1928373261653b697e8392a9d70a7c1c954e984560d02a66c6590d9a1744a669244a6eb228444f92fb102e166c37981c526e9534e14c94d2a9cf1adc17a54d5a9aa) (ReplayFast.packedGroup 6 0x531c0f0972b20da2ddc6c38d9d03920ca419990dea0db0a7c836911521ba5cbc484890b238614245ad5731881217cab97c29f0392362cb96c3290666440ab95cae311c223745338af50b06470c568972994fe5ca436982b72dcd58be16386c52c5e0d5ab94cae315e22bd4b608a7eae4b0ca4b6082b710f65c663d982dcae2b5c94aae8742ae2305e40689338ae1f07540154fd1896e3f42b7ec3a5077d5bee325850b082218a2b7cc05b0fc611dab7bc6d12dd713a437a56db8b8a07142d456cb8f661f5a1a9d70d16f60c745fd41f5ad9607d439e96f683eb5b2c1b881f5046e0d4c35896f9270b194439241f5ad965b6cb7b83712c620cccb7d96fd2e1a07d42f496ed227d07d61b896312dfa5bac9ae86b12cba08f41aa82cf0d7e1adc15a82410cd65c3c0a883db03ea16f42e184f527095c3eb7e970d06660dc4b88970f0ae65c5414980c702f25bbe09d8104addb1744b8e56ebae3228ea1edc04f07b600aab74d71f10f15b2eb6d83652e4a0d84b6552b583ca4ad2b65d6ed2e525bac14f96e906e24b3c93896ef0d961b94a9096cb2dc15ca61bc8be6ae4f36249bd8d1eae4b0d943a1572388d2113ab8ac5eb2e2a13fab90c22105655c66b8c88dcad5b5ab4287571f9d4e3a8c3c1515ba06213448ad571d8b9a3602b8dc66b03ee070ca7e85beae332884484968312895c5e049808908a55c560389252ae27458c7ee84b922a507d633585c30b7a137c0fa85f300ea0442b88c379178d5c3e24c86d109d21bd47508e9d28cd5b6eb8296daae1b0ca41928b0eae17126c2854807900e1bc2b84c0d90565223644686270a253f1683d84b71f895c1e6ad8cfd0a8234c2b82c3652ab95c0e14792a5052d5c0616685bb0b51485690a96ffa45e138ab7ec37917f55bee1bc8bf6ab870134ae156dbadb65bdab7cc37917f95bde9408742adb70d84b6d53798d9e195c2e685b926f21bcab7ac63304a15bce21a800aade34964a8a9678adb71d0cb6d96e8adcf5b9c43d56dbadda5bac1b892cf24e21b2c1ae96db2ddf0de45f756ed86f22fd2b6dc6570b9a5b6cb7256eb86f229f2b74c37917f15b9e37e849b10d55b96b3c86f32dc70ca45865265846e1934967866d24e21aa4b71828f23ee49948e9c5a923a616bab71c64d04b616a42d7889b8812226ab70c65717f229f45e285cd0c6613a433b96dfaa2a1bc2b6ec33905f15b6ea8a9258adb30decaa156d78ba218b497d87a5104e537412884330cf5508e2e8862d29aa555c14c88a1284609aab6ac66b0dce16fc2e182232da7100c2f956d18c8e1a5aa73c6a929cd5b3e32396bd275708d49d556cd847a4862b65d5152d815b2615e8147093a47949ed56c78db2472424892450c064acab62d321111612448e48635271a0d14350860324895b0e31a859aad831744b3c52618d7e0b2c9308514ad7f1b343eb87d50ea64724a369292ad4f5af411a82c903a2070c13c81f3292a5a9c28786af28c15af6b5c955b0a22144c25396bb885200aab5cc4a5084e143ab5bc423014a194c22a56798da659e2b5ac03b00d200e4033833905e55acea3082f4ad6308f416381f72d5f07440e156ad8d7618a2b55c6f5072a13940d18578ad530b1c9b351f3890a47cab53d6a70d7e143ab53c5130a1e1abc25282f503a2556ab4bd69725255a9632396a3846e09aaa71c5d129c6555ab50c64310961aa438f54d58cb218b4aab85d129a95a7e0e494e92b265442b4ec62d2d2a1d64a74569b8cb20a7ca495699863a0dcc89a5697a56e4acab4ac1c90456544ab49c2330cae171c92b859b0cee07940e282992c9e0a3ab48d293111612441bb86d92566180c9cb55499116180caa4568f8466191c314568d8ba259f2b45c49f275152063299547290209ba437c7230c2a21baa8bd5170ced5a0e31c85d12cfa536ca0f5457a8ae555a9cbd39724894b8624392e0a9d30ae4a74567d863e1b4c379563d8c465a0a9d7c62f275d52f6317967c801702fc00542e382720b8aa3cc12b28f10eae02783aaa4631b64918423986ce08e2304c62f2c790cfe304833e8d3b103ca5e45ff8bfe1a72aa1c6592a8559d63219674a5a7012c969542786da509aaeec1252bb94f561ae93d4a6d31b3c9b441b98b1206e23b1c5890ec55a2620384fe8743161c1d048718cbe21c2aafc64b2abd59a60689668accb04d4b32560d843a5832b29c21d2ca552461b59490ac630d7cb1845a3843a168a280c13f0a0157c609795f0a8ab07f4a2a54dd8c5a5372174c13905d154ee32f953aa91302cca4454538432514ab43c1330229212e332884a907f087c41f555187fa5542b42c4072b054b3e37192cea79b1b1c9e6552787fe4cd290ec3fd2439484601d9210a4630e04a939230ad0703cc0498158ad031d5c18a818707314ebe9d79542ac970b2cb25567fa4ba4a640a68356acfb4e5caa1567b8f9e20842855679864a1bca223d4af088e09b2b3bc2ab24fd4ae639d91ee90fb02942c5842310fa1154314814f02a60eec95c541985565062b3ac36d0e761c8ab39c36d0e455526248834084731b1c0ec884d2a9208e411a802b0596040417d567186da5572b37d5fb0b7947662fa85fd23b159b62078502a58f087c963566b8782008c0535669843209741595667881a1a3411085f2accb135c089566390d61ef4189561d877e58741e1566187ee)))) (q (q (ReplayFast.packedGroup 6 0x1744812576b8e7a19b43818c3d17225dac629858b0d8e192cb1e977b8dca1514617563dac7a03cc314823f02b15dae39e8c650e7e3184549829f06f25cb2bb1c73d18ca1cfc630896f12da32ac607976302a65af4b5c964b04762e44192976918a607540e181e503ee4de462d57638e7a30f45c881430e7a319439f8c6115260a7c1bc83252ec54ec62a48c1e9957050c39f873d06ce08cc93e94e52cf61bfcbbc829320da1e6c65b8d851aaa2da428f91170b06126c15e86d326e51e6e3cd8c971a8e5da45e9479b86ea1bfc24d8cab0a3e437488b8be71046208415e86d30a361e6c432c60710c941b66cd8cbb1b123564bb5851f082a445c1db93b120d95de601d803704d10a4e336823326660d9cb5e96a703a20a4ca438268aed30edcb6094dba9b653728c9c36717ce24fcbb483b72d4e464c96785e8995732ac5d296cb8b061bfc15e96caacf731946308c0f18a65dac2e883b70b324bec44096c11721473624d81470a3e1054b3d91ccaeef07942df442f885e19e2bb6d3452eda16a2bb9c0a524fa5dcc0ba577586ce144cb5e81d129294ec60e2881f04d21fdc9d857738aea527abb8c8172cf1587617a816305f116b692c86790b8a11a42d6961d080e15e2bb7d3cd27da5db620483beaed718c43168caaaed317445f3576587265d8c3eb8c3d159e1f2442a576387261f5c3e497650a3e5d8abb3c02702b15d9640d87c9222e5d8e607885515455d869d085752e81502e363940aaebf0edca35575d8b061a6a80ac1f720293c868af84331e41480e3229202aeaf104428541f583ea1cfc3a08da12eae2df4194975d1aba05540758bfd1a6651a41bc82b709d20434a82d5050de95d760fa87410e7e5d4abadc0f905ba5c7c3d85759887e09341c9575783ea1cfc3a08a5306ba293c9e397559aba5d4e2a48cfeaea3120c99c574f8a3e41b2a0ec6d328395ce60c5909ea01b17142f1900ca02b1b9c97f50119d1a4b0a138c16104e1403637986cf1b310c2631f883683eb07d4b9c83089eeb3dd40ce90109ef340540ce8f789ee33dc40ce900cae9b03b49b6574bae2612dc25d91509f8b3f1483c501786c24a027bdcf7b033a405aba4ccbb064a2e92ba3c18703163d32ba2d7432e893f6e7ec84b51fb55d16805819d1edd5d0e0c3818b1e955d060528178ae7f41840c9900a9f7742742b9913b096e44f279ecfbb033a3cf2b9ec35b27595ce61c3823d280a19b439e83332dc64a0c940873902be1b9484f84fd030e40aab9bc4b7228d5cd66ac832517a54a3632d928c9e93062c7a4573380de01b419c56e3adc62de418e8bf8adc70c94b71572f95e60c9453e4fd19fa2444aa19c38728655c5628885130d7e189c1ab4d919b3636142e48d90a85b17446ca4dff870e50b2184c3091bfe1d0a836c3b720da445e24d91169bff37fc51f823706c61944ad793c72c5f355c2a48cf8a68f4bec3fb93469bff4bb46ff54e18c5a538288bc4150a1537fe3288363046e0ccc1a9955d0e4a509c35486af0d620d5c0aa814d222e04140b0807500e604ec138826f0be60bf46ff82810b7e00a41ef84d92c6d445e11b83630ca21c943588357029a055435786a9222e02940bc857303560444b17511786c6557411b86510e4a1ac41ab8155227a3f5488b97350976174489b94fb227d5b2e36994672d81541618a87bb10f151ae31685d121fa53728e1d73b2279437628f90dca1fb20d433b50a18f0620ca184c3090e8541b6a82859c874b0e94314502d8c3611327c5c31d28fa5b2c1c9430f874a0f12184c1f52e2a41b42f5836520920a648e197330612361c6ce8bf7064a0c3c16396310d8a09fcb2e8cb9076e5ce417b8f8b02b6039c8508111030640b2824c21f06710c3e6c385eb16ee4a840e4923321bd0c26836829906ca17acb9b96310d8a0a0413c965d2e7205540a1814d02225cbcb9e85832e7e356ca358cbd17f6126c1db8415209243f4285830f06124dcab9fd72d22f20edc5d3573d9b1635246568be90936105436983250a16207440b96790dea1714b7684e90b7e1b9c690572fa22e5cbcb9a57378532470c11e85eb0e0e4a841a981552e6e193cb2e86ad0d624d741408629227a10841a985eb25420534082973b9faa12ec25b91372276101c1e1573786a617ac950913d222e5cd4b9b85d10a3e2e9c9878b30ae675c540fa906d06ca08f42f583570d621adc35f82c7059e1c9408281110c2a21a40b985732c5f1374b1b51c395c62bc457a8a7f0c5a1744b608881104e19dc32d8ab4a1bb18b42e8849b076e1054b178598a0db41b40a1836502aa470c86e86c52cba5ce4b998d871aae32e41db851f22f15ce616383c5078e00a403a807703ba0ce417a573799320edca6e92fb11025b045ea5733853e4454b9997359ab6147c65e5733a22e0a7cb97d72d17aa147c5d3572d864a5b04b94c3930eae221288bcd490a3e32b286ec143238643745bb8d871aae07242c186fd09362fdc9f992c2a1bb050c8e1829f222a443c1a8834f2e52445c2e885c716f6356c6cb81c90a3e437465e81e12cba1aa4b8d5117853e445ca7e90dd03922d6cb95c54916815ca614f8d8b2e5a2db28e1cae315e22bd4568849b23861b14b2e8aa5076e147c20a94dd2c5f541428551c3a386299a836c3652c5e41b2835d06b0a1244228e1cae30b065ca457a506d86ca) (q (ReplayFast.packedGroup 6 0x1cfc39e81f50c1a210c3cd8c651b362bcc5fc822b0c660dd414c82bd26161f343e587a50f7e093c0e2977f1482290c33696bd059208ec0e181e504f20c6439c86e51a5d1e6e14c873f0e7a1e6c6308aef29de2da23cdc73f05321cf48a1879b10ca36545e995452d164ea4b5c86bf17dd219639f873d29de580ca82968b15c11e6e1ba8299204229f44a0893f174a08ac3cd91cd02862f4c385827904ee5af416481c3176a075432d975f17cd1e6e14c9021127e25041ba88650f362f4cb5c96bd2c3a0b2411d81d50e1609e40e15021a9de41b481096b926f11e6e1ba86ff0f365ae4b0e906b14fa2e945f3822b10aa5b5c3e6514385322e441bc83252e52316a80fd3b11879316e33696790b8a173462d86e30b7e09e439c48438c1a1cf415388431486290465b977e9b0b08e48124cb786ce19b4b5396bd0e720b240e886a92e2d210e0fa860d203e210c1b382330cda1cfc39e870302024f8465b870b146e28ccb53410186ce194c052884d2b5e05d40bb81d903a215d408093a1089e108492e8063078532de1b382330cda1c0c81293e10e16144424b96b52d4e2504b658a1e90870a9c80f873f0e7a210c51b8a3316d20c9465b933d19ee47cc9d084230a92355265bca33146e0dd41b382330cda1c0c65b902527c236140a996b92d7a5a9c1db87392c960f140e886a928c2450a421c233054e19b480f82990e06464c329884308465ab2421c0a506ce08cc32995af267a5bac42681d103b2071433688432e064b3c8fb533d86ce06ac081974090871cb405283670e7a5bac0ac8027003203b407391f32e82113c2b983b12aa2581c42185bd28d25c4ca3594e10cae4cf2b89cd7f2e4e33aa8c9c37506ce08cc153866d0e7e1cf4381902527c2054cb5c83c523265c4c96787390d521adcb8191f72e2f5184a735713829e0d9c13f971300ce017cb535713a0920444ba2857302b63f6eba58fdb2e25464e381866d04664094b5c83c5064a5d244a0919283af194c30e94b32a8e56bc0eb56eb8ca6005c04897172a8e075e0eb91f2ad5f3df40ce9018a6e708d4b57501f8e7e1cf4381866d04660d9c6328c6112de25b45c89373064a1b4c11c884d18a60714a7044478466111c812460d8c1a07d480f5559853e5562223c6530466162c9e681d9088d4f8637f90250f354dceb3d90258b1619349e683a52edd407e39e9025203e4dcc5798bf90e7e1cf46cd829f045618cc5208a4306ea0af498587cd0f961e943df824f038a5bac6ac96bd01d60b2411d81c327c234bab75c73d2ef94dce39f873d26e65514b9a960386ea0af419286d32c062bbc98587cb09225b863df87d5062a061c1ca5603a0465514567854915654dce1ba906d14fa2e9411591cd20df2f4c0758bc50a9e2ed2836c3250da641ac577976526161f2c07588172dd634aa835d02101d65414811c29f29dd408681094ef159e051c4325021853e2a8c56781472ec5407e812873d203e55148358c3ca03f1cfc39e8c6115260a7c5c88c65064a25bc4b6967b20461b1c61e80eb0a261444b5e8c2f0c2a129c0ea84e9021a16a408b90212c06407a835c73d2761408e39e8c6517220c9439f8c6115260a7c607967b0a3e162c363906d0e7a5dec381906b032603c4811506ba0d64db40c99022a0db303c28f8a93053e41ba812c66d0e7e1cf4119836726665dccbbc94e52eea4cc4b3d879b1ab2051c836479ba04a2fd45e981470f35409615e86d3204a355465b8d850936051c28f91170b064dca812c79b028e325cbb48d468c1b07d43064e0d853e0e5a655d4a527b518360a1873f0e7a32ac81286ff06ea1834bb5968b27525ae427e84970d7e2fbc6cd8af31a5e2fe442a829f021a1b7c15e851b1c1a1a9a5f7c375028651a4a8288550f9a1f2c3d2881717de34ac5b484e927fd2fbe11594690c660a7ca778941127e5b84127955b17de0714bc0c23b2e5f07dc0e15505a8d20dd45608a7d2e5e13a408682bd2a095dae39e976b2eff3564bbec54919f55dae39f873d2ed635542a48cf6aed718348128cab0e7a2b8414f94ef2e6b2f4c6cac54917692b8639e8acf093629f4567866d0e065b2c570858b0d8e192cb1e86e50a8a2b02306d02506ea1bfc65581430e7e1cf4b9a81532d725dac5218a411b362bcc5fc955b2c9618cc1158855053e0af411d87cd0f96146c3d287bf049e07140e181e503ee0c646ca8d2f0b0a195c8ee84110c195daeb5c8375028619b4b0e8a3714662bbc5b4955b10aa0af419286d304761f2c24887bf102e1f5418983152d56079408682911a564cdc8ee561d82a6050c9bc86330456215414f87cd092253bc3d287d512822e9449f824f07265b5cb2581c506362f9c363961ca6f3054c46c88d7154629f4b97955b2c965da411d8ae103aa070c0f281f726f22ba2b9ad02506ea32ac39e973515e632ecbbe8d58ae6b1cf439f8cab204a5d94bb59734aecb0dd45778cb72efa3552b9ad02506ea32ac0a1873d10ca5cd4bb2486586ea219453e8ba52efb08ac8e6486589360dd437f82bd29de1b4c551851f222e2074411886d0a362192bb5c143053e2a8c5678a7d2ec7147c88b88230a3650861ba93daa04b32ac336873f0e7a1c0c632896d12de2a4c630829f2ec65dac0a781532d7a5a2c2119255047630bc27e8b910c5213a408683250c96408480f8c532842) (ReplayFast.packedGroup 6 0x147ca1c87a9227d536e1ba8344a8d7197c93154398a3e50e23f9c1f50c1a0cfc9bc86ff0fe61d04976836b17ee2bc4aae93f3064a0af41b9930b1b0e1f2c28d85830f7e205c35383132dee1bd49b484a903ca34b46c996d522791fce14c81f50c1a0cfc9bc8743197e2ff419286d3057a0dcc3f98d5d27622bdc98587cb09221efc40b87d5062a5bdc37a8395020e34cc27281a3093e137426d85790a1e1b9ca9347f386e60af4369832505321bfc24d851f082a17e43f98af726161f2c3e784910f7e20843ea83150a164a7e0bd83948fe7191c1b382331d86539413787831b1a02543f9929ea7c32df43a08b76a7631d0c1b38a53149e5b3a9bccc690e82318a9b9c63325f61e9441394dd04a219ec1d880952e454b0e115824f263a54428c9d6df24b143760a390dca2ab455416e84b70976536c37b518d8c9e0db4b3880a524fa09a4313823508aa5d84ae981de97eb196c5fa51558f6e1ee497d888529ba12d437b5143876e537289fd6e90de5445e0a180eaa0df0f0c22744c1a68a0ec4260506d8c9e5242798d1b908663cc2260c5a905f2171407c84c091131b444444f1f9e3e10c478e506b80ea201e03985f28983201c26050218c6607242e894e10b361a8498650118c5a174433a4bf588da19d241ac65b0ba218b41db846d29ba20d433a4425846649f219fc60d03ea109419f8a7f17260a7c5fa970d161e3f161ba8ea9a9da53a25fac66f0e860dac5fa4c5baeae114a5faca7f053e2fd4b2e955d0d8a2fa4b868333161e07242e8913f29fa437a5fac22b174e18ccaae8be90ba20edca6e883d10061e9c43096f50cf610d48c694fb22f10cfe212860d0cde1d0c1928ea917ea1c6438d8c5b2046299c5978a3502861f2c959833f0936126456880eb1585316e30681f5152a2c8414f837918b53e2e063817098b73e2c0e28c5a97eb3aa41998325084a1834337874303ea2fd43618fc52046299c57196cb2e4a12c489e4fc5952a2c84b418c549d531094306866f0e8607d4362836b17e90d261a487cb0a1618144364c5b864a5cb41c98c550fb216a440b8c5a97f317ac8244bf5acba2fd4811955d154a5da45714bf5acba3044bb4955d18a91096306866f0e8607d47e2970d17ea0db41198333277e1944380866f2ce22fa42e8913f0bd219ac3148bf9109a109417e83892e052fe65f48ba729f60edc89b4bf58c1a19bc3a1836d17ea3f14199860d2e1a19bc3a1823306e60af437f86512ce240440e2884d04d644d4153967104661b4c9df86510e0219bc13c82810c522fe418796ed0bd259e4754916722aa21ec257886aa0231b4c37f94e116da5444808913d0f7212a444286f49f8b183433792ed0e853a5e0a38c6186921e6a62dc5c52cf12fe632896710e4a1aa42df96d30b852fd60fa860d17261b4c192866f0e860e241bc92ed16420ccc15b8e971d264524b388c552d1a220443d92fb10d612bca6e4bef8cae1734b784b798db621b25bad5190f952dc63e5833f2565226e9e693ed1136111a0ebc0a5267a075a5b5d47908712c361649372908719a437185be8c1b07d4306873d10861cfc5868c651b362de45798375053e53a424887d52dc60e4a586c73d10860dbc5868b6b0dfe0dd415c8b7129d250ec3e08a7c96e30ca439f873d0f9612443ea839306520ccc74695190da629f414f8bf496d72c34421873d06522dac1bc8b9096d71cfc39e8c6115260a7c1b783930fb2205c1998b9118b6440a586c73d10861cfc5ba8a65163e0a7ca778b0c95c3039c08248438e7a210c6328ae10286051c6ac80eb1a5e153c67d4ae196f20ae41ba86ff28761f2c28d84910f6a1f541198b791482290c19996e317f20b7416d8393072a03e40e282992efa3564b5e802510ca36242c18ae10c2a108c187826d1fb648bca43974295c3143c8ee84971a5e1b7c3534a3586e636541c982a305722b8219fc3731b2a0e4c1518b2f0da60ae437f8607067e1a9c96187bd10f61ee451a4b2f85720dcc6ca93db07261f2c1518ae18f6a1efc40b9511146b0b7407e8b6a90871cf44218b2f146a0a641ba8bef146a1cfc39e8b75120a241c14c83752dc64b7c58686d31f8a2d64b5e8ae1161a1b4c33686f52dca13a42e285cd16962dc4372901f83ee16fa1a4c6ff103a208c436851b0c0e0d2251ac73d146a2cbe0a18147165e1f040a1873d20dd1f0615c832906ea1b4c6ca839502f60c543de87c10f921ecc44292b305ba1bd4256833e9b2b1b4c15c83290dfe1f643eb95190f92181c9594b2f96b203ac5a5854f167d28d6119866d26660dd439f873d165e0ca415c943b0f9a1f2c24892fb0f6a1efc40b87d52a220b741c983950182081407e8033065209141998d95146a2da43ce86d32cf20fec37a4d9581fa0ca41228b6b127e36545e996bd10ca2f9c2e894dd09721bda5b5c6d32cf207349824b2f846619b49998b75120a0cccb718b0d1f8a2d64b5e886516d65da4b658b2f092e4ea27e2c549167d2fbe19494ed28752e9620383be9087210c14c873d163e0ca439f8c6117220de415b86d318b62b8643c88850f765a02421c73d163e0ccc5708143108603ac6178aef8a9e307a570c73d046619b4194896f12da1cfc38188432d7a164443292052cf52196012864d03a609b4135816d02ca05aca438fc5245e5d12421c73d203d1e6e28f91168c1b))) (q (ReplayFast.packedGroup 6 0xa7c305860108325bd43049259017e176cb7c5603883a0b1492081f50c5e14843899555912e1d5c448881726f22e2c967968114d110761629241045e10b40fa85572c064a1420e50b787160e4485b441d8c5e1484389888b24f622444048893104e1e9424d850b0c16180420e84192aaa5b4c14f96f50c12496405f85d10bb61bbc23b879709795b4e53b96998dc649c2b19c64b0b4d580e0fa862f0a421c4c44b8757111649ec448881709365bdc9bc92850a1610643368a6d29d60dc496787390dca2efa162d241058a15245c047e5806200d426147978ffe1f941dc42c5a50a580a0dbc6f90b0a195c2e686cf0b724de43c181b706520cac07181eb0f2e0b12b01c22f0ca607d431785210e26222c93d849b0a16104433696032415555631787131122205c4498827108a173436785b7249e19d437882a32aa94de62e686cf0de5490611781f50c5e14843898891102e126c19296c12cf25bdc2e6924126f24a143178713112e1d5cb4c5379ac66050c31785210e262244119810126f158ce0a186d3064a18bc29087131116126cb54833326ce0ad4b8f52418c5e1c4c44b8757111649ec28584112c665a643368703070e08f493892cf0d661b949208d18ac6719b43819633295e16342c58c4cac6719b492496038d6649c28c6c70317120e962c5976f279a19343368233074908be0fa822f2c664634b6992850c5e148438988970eae224440b9602ada708bcb19918d0a421c241928333250a0dbc89e518d8c5e1484389888b24f6126c3cd850b083246345ca568186e253aab19c22f2c665b4cb40862f0a421c4c44b87571126209c534829f2dae4b3c5c586570b9a4962b6bc3712dab06041cb56d38c5e148438988970eae224440b83252cf25bdc2e696812d3319b4b4c94eb2d9f0dc496787390dca30a2b4cc54915055a060a182c71bfd58ce31785210e26222c93d849b0f36142c20c8bff27e70d74940518d912e1d5c1928a97053e2de61bc8392845f18bc2908713112e1d5c4488817045e2de48c693f32c0719b457c83292dee2e0c372873906e250460c08394a7e718bc290871311224de619993790a922c4a9f0c371259d4de636983250df20adc3dd518d82860e1c4294b798c5e1484389888b24f6224424d879b0a16181420c86f9172a5074591422f8c5e1484389888b24f6224440b889325f61c0c1b3866d0466409411781432d521834b608549182d18365bf9143171108be3cd9281180e5b045bf41f58c1a08bc0fa87411b4108d621187050ca60294b5b93a108fe4ea4b5e96b907861afc11a81d310fa09b413e81c296eb08ac956433f8b0a2de20fac60d045e2dd46ce833f1b4207d414c829f231a2bd25bac60d045e367419f906d1b4116b60ea85ac867f18341178b75067e2dec65e937903e93eee1ba834083eb07d4306822f18ce2dec15c835306662fec1b983931d521f643eb8af50f6a1f241b682dd284203e47dd8143034605ca9bcc60d045e18c414c829f15ea1944b38836d046609ac6c581c5076e167441e87b928fa2fea939c491282147361ba8147227f1e6c939943aa22b129c11fc23f047600aa87ec46d2c81403631890fd23a92dd60fa860d045e319c19f86c506d658cc976872515ea18541ba858316ea4774698849917f63f4637f82bd26161b7c8f24b75845632f48e68d5a867f18343a1422f845e3f44327874103ea183419f937929224f849f9864f29221d0414c918d15e22dd42e2961d17ed2dd657883752d3e53a46c387cb0d861ed45ba85a89fa318340fa833f26f2580c9f0900d06521d0c333822f0906294c89f86450d2a59ec1b791152206566ca2e95ef0446484c0a08fd0a01b183419f960327c208bc3a181f526f2120c322866705321a54b3d8af706ea0ca4b4f94e91b1a1f2c40b900cacf702949d0949f089e09b4210948aac570bdc07c84bea1330e3484c56038c1a580c0fa833f26f21d0cb3d82ab2c5559ee30687432c0608bc24181f5067e4de4ae9962b95ee53bc5fe5603845e18343a181f5067e4de4b018af70906191414c86670d2a17145fe961da6164ef4b3c56038532120cae9c367014a527c93e5505855649f289fc2ab227d53fe1ba94e8a76305ec18a47a9a9fe50e2117c1f50c1a0cfc9bc822f0f521d049d893e127e73f745fb53b18e824bb457894ef17ed44fe7e28af68f5318340fa833f26f208bc3d493e117fa3f7619483731b2a0e4a3f9c37523991ea6117860d197e18340fa833f26f22ff4a778af70e860d9c15593b11aba147c88a422f83ea183419f93790fe64f8411787410f512dd60e29510949f18fc0e483b72a2220e42ce47a985720ca437f8bf706664fcc3dd87cb26161ea457847bb8f6a205ca8c82dd0dea12dc75147a997ee0db41c49698845f18340fa833f26f21fcc9f0822f17fa1b4c19982b906521bfc57b836f26163a345ba422f8c1a1d0c0fa833f26f21fcc9f083330cce2ff41b983291b2a0e5406086d3197e294c5278a4d14a20ae414c82450c8e08cc1178d8d0b161ea46ae87050c52109c3fa900d10f621e43dd831502f658aa3fac6472ca2121cb5e83bf03a616aa3d4c49b0a3e5c7c89f975b10f208347ee86f501fa13bc3ce422f86e61b4c15c83290dfe160c1db86372a321f2c3fa92b327b608bc0a187a91aba03ac699849929db519cb7b47a98936) (q (ReplayFast.packedGroup 6 0x10720eac2b72a3106de0fa81b70a2e44740ea92cf18b2195c1908a910c1219b439c86b527520c62190c517223a4b3c941832117162e3a190c4990f8e30b20eac1f5036e145c0ea8b8e863330342368c1c83ab1cbc396837103ea06dc88e851712d6259c317831915220a7c8ed8bbf1126225c18e88270eae2c741cb81a32d7a5ae411d82c9064231640fb85bf0386170c201821d03aa17ca190c29f0cae548462886c70b590c66397872d03ea06dc88e85050a2e18bc38192830e26224c97d823310ca0c7458e9241181a0c648128c51076e47542e285c718b216fc2de82792aa2449218cc31d163a0c8c19081f50c5e1c4c44887bf11261fdc97d82450e5e0dc44b289690e06155c14c82a3088e31441db91d50b3a19cc0e685d32c821d743af878f104a213c2aa81b50631219628b911d250618bc38988970eae22443da837112d6259c11a886505320e4a432d6b912d6259cb5e823305260ccc58e82b7293606040c382dd20f6219481980f9078a573c7ed528392d6259c29582351819447628b90179876152460e4b8b8c5e1c4c449884511221c0c37c8c590cae1b749f482b7163a19b4119889b18a2171c92b92b5249d2dfe14f860b0c02107cb7a92590cf202641fc92ee8a2f340c28b45dd82aa5aa228bc5dd0c5e2e2c1c390171126222c413927b0a2e2f44290849b259e4a0c0a18b7f0f362e8a84cd0992239145e18e862f202e222c28b944116ad145e18e849b0a4249ec28b50178e26476c2908acc971717741c38b8b202d463696c8476a02f2f442a48bb297175cf418e8b572e7a48d22eecd030bb92a361b093c68bbb17745468acd177e0de45e84a8d97a20e1cb9e88e986660d841bc91348bbb18bc290849b0e26224c4458827202e17744748a8d24f64b3c5bfc70314f62fb4a90866d047a49c49418be50d66050cb7d4a8d86e22efc53d48e98c5e1484389888b24f611fc5d145dd870e18bc29087131122126c37c92cf0bba0adc9f48c0915cd177631785210e26222c93d849b0a2f1c0c336823d24e24a0c35981430a16104431494050a2d13060c0879a88ff4a143cd42c5870e5cf20dbc1f5036e0b1418d8329064a17745468b852d164ea435786b508fe29a45c191db1122205c44485c50ba217345c48b8b0c96169c9c7939488ff4ea435f84970d5e5ae432984232d6e4e84aaa803d08fe1b442748235078623a40ec84c0951b18bc546889325252a362ee831706520c949f08317070e5cf458045dd864a0ca43178a8d16fe1774449889125f621144138817231a54ac5c58911121a2be430696bd05920754bc0518d951a0c945c24b7f8c5e463444987130a562dfa8c6d2fb16fe2be48a1918ca95f4bec8a14a8d8c5e2a3494988931a0652baa95c6570b9a1b3c2db92590de222241e484e516a629baa75c35d278d52be19293e1904e49941c392cf1799499632b85cd24b229c2546ca8d1a070e1c9474b538dca54aa546c62f2526224c413884506522a341c3973d259e2d4a546c2370c5e195c2e686cf0b7219dc0f282990cda0e1c14742c5836e07d41628a8d1a064994b4594af1122205cb7b9379150a30a49f08bbea95f5a2c8ed8a850a9e2a0a932ca8723b62efc4488371102e4de461bd2cf186d340e546926529d64ea435d95551a065454b7b4d038c5e108c3818d03171619a4a575555ad16254c4a88234a9d72e14932c6d324ca5bdc9bc96c12cf21714a4c88910f7e555461b93e129d55556b458c2924824b3aa75cc370cd255ba920d3a90d76108c381872f295d340e32b85cd0cea11a49d04a8d862e526444888172dee4de4b4c8a8c98130de45dfd1db105a53aa546c90f1a050c5e0aa9544858b06dc0fa82c5062e18bc54695550bb92a369329379151a0dc49678b8a951b2dfc317852b0e26224c44b92fb0eae450c8c68b85122224345c4833304660e4c1ca82992d7a060443243178c5e0c5c9498891112e205c3ab96f726f22a341b892cf121e2efa546d4eb2da50c5e31792931122205c9bc83172d322e7a18bc62f2526224c97d91431122205c9bc9699062d110632685aa862f2f842209280858b06dc92086d303ea18bc16285dd1122225c3df88170eae5bdc9bc96790dea1714272831706e24b3c61487c78cda2e8218bd4eb150e2a1454686e5093e19a42df84dd03ca041c18b45dd8e26476c2958a80858b1b4c0fa862f24ca5bdc9bc96c12cf217143e3871311221efc1628c011812301c3728669259e16fc9f6837103ca4c1458842c5a6f25bdc33696cf03ea18bc38988910f7e1b4cb3c93790dea225c3ab88930fee13c42ee85db058955be6118c37186a1b942df93ed03ca4c1458b47c78a561f1c601894d18023024b5e901f8dca19a480f526590f61d4ca4c5241836e1b4c0fa862f202e49943898891112e205c3ab96f726f259e437a85db0bba13c4920862f0e26225c3ab88910f7e224c3fb83790c5e0b161ca8393054619cc1628187057f0c5418b82bf008a55bc0f652658c5e14ac9498891112e205c3ab96f724830de4a758a9b1532451e0aa80ea921f1b949384441870e499220ec1552e290b1601a802f088108be2749146836f07d42ab822f085a4904162841d2c060cb41958521093618bc389889110121f9444b8757111649ec40b8893104e21143d2890f14d20a7cb40850b036e2e2cb6b92cead03) (ReplayFast.packedGroup 6 0x1d5c445927b09820e5211ac36106ba299a0dbc125097d04060fa87090e8607d40db810106ea249411a870f111612442d88d5317e650840a182bd01d614449f8849710e908d65188a2f0a56148465a8d532a8a08d40a18aed14ef215449ed2b723b524ee2098836924b24943878bb116d124965b4889b91362ec4474c5fd2525226e19286d3057a4acc5d887cb2526205c2fc84a90de91826290814591d21c3a080c1f5036e05141ba810088eb487c19741018c5e4a4c445849111220404304889b08ea19b439c8bb30dca153c5e14475a84211d40a184990e161f1c683489ba59e1ed437c852b16f20af498594212566050c113870b1a9a2b3453b93e88c134b3c31792931126209c44588970eae224440488450f4a4bec38186f90a42126c3f2847512762fb433686570e721b2c43a82b91616226c53d822b053e2efcb7a824f0c1258d41cb8207025202fc20a8b7e91372fb444d83672d262f9223ac2bd10ea1b2c9e741018c5e4a4c4458491112e1d5c5b98b1d020224e449e8bd115f611d44928a7a95f72c2ca1d814301d62f0c2a78bb288eb0d9cb53410196e61cbc396862f2526222c24887032616508495981430c0611d40808acc88eb0af431792931126209c44886f90a2203ac24b887527d21b7c57d8cc91a4a274c4e8846d2d7a19d40fb93e6820318bc949888b09224acc11394210286040431792931116124495994212616224c3fb92fb160e27bc4f6860b044e2d5c6c28d4523aa0edc2ea843f0872167442c84750f161dacad64b8b8dbe21d258ec62f2526222c248852b163a2de649c893d17a22e8caa282350286215453d4b1d8a5618bc949888b09220af498594212566050c1138607163a2b34aa28aa0963b050c295862f252622443da86f914ee21b436f8afb02030404583c18129352beeaa280eb190d040664a810116ad29de24b84b10a2232540808b57063a0b72490c6f109565372149c04d009e170a0a2c1b703ea0514149837516e618bc94988910f7e222c24888970eae24644498827259e24849328bcc92434b3c317929311221efc40b888b0922225c3ab89191126209c422870b02862154a958a7692330c9436982bd06e62e2a149c1b706ea0a4a472c38b249d0a4e0a281f5036e2bec33692cf0c5e4a4c5d88891102e1ce435a86e5052623949d48919173e4dec5cb48e5979a23945dc42938c5e4a4c44888171126222c2488bb1259e1ce4372823325f61c0c2169143160e1c2c149814328762482583d11d17952bee0fa8b73036d248657f8b0711cb1734444414583ea06dc396872f11ca18bc949837116e62ec457d81450c5e4a4c44584911122205c4498827108a1e94381952b124217444448b1d04560a7c42a9373028603ac5cb4b1d94d65a2c5374afb8c5e4a4c449837116e62ec444b8757111612444488817104e211457d952b124a22c44598a772d7a07dc2df85c517ea29b257dc62f2526225c3ab888b092229c4492c29f2daa2152490c92114d6244c48a8b9f04560a7cb5e8341049e08ec0fb82b5038a070a490c4232a8a050c1a28855044e29d432596ac828b18bc9498bb1112e1d5c445849111261e9497d8921124a29c4115829f10aa2efcb7a94e906820e5c127814506560cb405d82c101321dac3c5875f039e0ed4a6e481990324a4a472c72f06e207d40db862f2526224c97d8b791762315c57d852b228610b41b8888b09221c0c1198293224a185444988270fee407c65b88e311ca2c1432d846d2d7a19d4b2081d30b8a2c72892d6ad0a2619340a1943b160932de80f8afc852708cc3818293204a0a9c497892d196d2bee317929311260dc444b8757104e449480f8afb11c6239411a501f912e1d5c4458491203d4496397872d06e20d9c48c865b05260a6413c827f072e19dc58697470b8a173402585bf12625af2149c3672ef20a4a48cc919122e08d45ca4c578c5e4a4c1b88bb1112e1d5c445849111264bec3818233223a2f2c8a18c56a23b249c49188970eae222c2488d852239315e5cc83710466315c88ecb01203f0ca462cd4112875315e493892306ce36144268bcb038a1744b614bb1912e1d5c445849111221efc19286d3057a2e2ea1093b107292de60fa8b738c5e257e94988e9911616c6248927b0a4247c228bc6d328c906de0fa81b70a2e317c2d88aed23b622441c388e9251e354a474c6f909364b3c5f98d8f27d20adca208b728b6328c45178361278e354c2a48cf48a2f06dc0fa851711d22a3c5c691db112e1d5c1928891102e5bdc61586e527a20e4c14d839501821b4c37a84f109de13943df895f0b5a30e424f8b5309ba4774b5581072a4e16c415f4b1d876216aa474cb1d12c2258c11a8c0b0a5618ec3898891102e258c4b096bd171a0c9447496792dee315c2e2901f18552c762d68c3891d3161437c832511d22c6c4b4c1d512cb224438748e9864a23a444888172cf24da42e293ed189d23a64b089630e26471c31d8c4f0472302a2d6c5491835145e0db81f50a2e0e1c94785ac90cb0c94b7b484f86520c9458445ad870e51042d68891102e243c427852110ca0ca42a28b4690cb19b440b96f710ca0de45d8486586664522427cb551a0a209619496f68b5b476c38785211595145e0db83870a2d15563ec8b788a2f2da4b9e832511d1075636981d486433a4ca8c431986c2))))) (q (q (q (ReplayFast.packedGroup 6 0x15b4415882925f6205c306917f8da64ffa7cccc451e4b2e1cbb48c4098b706747fe4bc786520c9457c48e1ab364daa3fac7f50a4a147c61947f5980a146460142a58e9608d61c3942683eb573cba2410183ea040439f82a5046a1fd4b458d3109321914211968b1a62199c3028bc718cd1fd611a82a502021cfc0fa8cbd0fea319c31d852b0e26222c24888e101d634c424c8bc7a3d22fea470c14328422fea3fac1f5020208d439f82a5197a18ec29587131116291c5258155278e03ac1ae8d3116f612645fd835306661b7c15b971e846b0a94080873f03ea08d43fa8a8d11ba120c322842308a611349118705013e199c5e3888b092223848ef92a9094a129c901823b129200aa470c143029e0dd43828855068a2384113925524052f1e333870523b64c844708ae30b160eec901823b2ab600ac25391de951b120c9e248dd86e6223e44d887197621c3a3fac7f5111e0c9415280eb02021cfc5e3854f176d1fd6152888f01d607d411a81010e7e1fd446e92648feb040433382a5111e03ac95481f50e0a1cfc984823305565a3c9998427151a47449499321191631ec2fb8cad2dee1fd444085c50bc621144388cb2951b0a94447810101d608d439f88dd91222dcc40b96f7178d223e0fa8235054a040439f814311ba49944458b730922223c53f48dd8cce054c0a7833d0e0a191c984823305564ccc92a968f084e556c1c48233282e5c0ca4381bb04d9130632284478846114a11ac2a502021cfc0fa8667088e130432284232d1608d43028a95164230c48ed832911ba2242302c70502aa08f4a9c423585a627e411a8c3123b6224440b8f252ded13060fa81010e7e0a94223870924ca224c44887f70c0a11a42ba86890912130462d897312ee3044590836f2d7a14ac1949751004a44f409c810489830b4c4fc823518221304610863d0a565902302d26511221c243028c5b18220dbc2958a8c98b7205c37c815501d60ccc1a996f719162d345e3852b24c118169328891102e27e4608852b0c0a30c40758a8d02be15e42728c5b1e4b0c945c94c5b8dea1b4c5c94a8d951a4612302c817101213a4444860527752a366088c2108ba118c8bf8f992bf6031c8bc84331e4927e60aa9408888f040433382a50e7e07d4323930904660aac942869518b617144fc852b0c761c4c449889125f61ed440b91d51112111c54683290de61a8416d81c504d609b41b0816501d630c2223c23326661c141b38447278e3152942d6b90cfa120c344868f08d21cfc18c89f912e625dc610852b0c76104c3fa871318aa224c1db87f70871237640b96f6846b2a5446e88e1046a4f1a932d1db23a22a92546cb211212242c54649f9982226744d08a8c911f0dd442a42a582021cfc932888f090607d415289f916b6316c56891db11161244a7f4c5b8cce1914155967b0d2927e644781010e7e49946ad81f5054a316c4fc52838de212d42cc49f993f227f48ed932115a208e46a4526583ea1824152488f83ea0a94080873f23e21c3c4478d5b18b72f545b9c37317612c768ea83b72a15223e0fa82a502021cfc8f881448a2f202437c858323aa0edc43686e909790d461b98516854b040439f81f5054a0d4461f89f913fa356c24186f917aa1b4c192888f16b60ccc15b8b1d0f762b4444891da963b08dc05293a106c2213422784212cfe44f40e995d12e75223e61f888f15a2476c4488897102e1d5c5ea864509062c7433382e886a30d44080873f14610d46152810124461c1c24d81f50a421914241873f06a20ccc1a98ea50e1e44f4445927b16e641ec62d83710cce08f41ac8629056a4a64b8f8a4b0da6252262dc5210e1e225c3ab835328212dce0a1816518b50d461ae96cd03ea1484080870f111649ec1ae8ec5058e126c32293b30e0e050c1a8850b08224a52447c35d10eb08dca8243cd879a223a302c5c509810a96080873f054a18141bc8ba68c0b07d4080873f23e20a9458e81f50e1e222c93d8b7289830ec41db8c550c824fda152c1010e7e0a941a981f523e21be438788911116225c3df927b0eae0e542608cbd19322e9c59886d303aa0adc302831502f62dfa260c1f502021cfc1a9870f112e1d5c1ca888b24f60ccc43a84c117a921d60fa870f1122040439f86f910ea356c5ad92619d46075243ac1f510ea1c3a920d5fb0b4d0a960fa81010e7e47c41528c67187e30445c9863b064a21d438942a582021cfc15289f799321eae2a48c7a85d30c94b3c83930b8a0a6434a42a583ea040439f91f10e1e225c3ab888b24f6224440b835d058e5ad433793b3028605340a8879b1ab627dc4fd8bd5064a1b4cb3c839507261bd40d1812b034e0834277875f0f560a94568913d2e664ce405382e91e4a093487442a5848a0a9290fd225238d47c62958521193147a637c8373057a1b7c2fc91e92525447688e861f0d812e2e15e8b8aa24b534c1c9511d85924982884d64b0d810cfe37c8499067d407e30386a30681361698594e9161d32dea10943b161d2e2e24c8b8a996b11a42bc4c578e9a1d9a5fac653014a51f41c98bcd838a0a641364b7987f22de25dfd09922110ee62cb83b896ff1484b854b79817e463404c4b7383321e6a58ec37917a92c2e1639362960f0fe43af4afb8d5e1452576c3b72c8128c62a48c20945f222c93d84c0924b0c745df4875912e) (ReplayFast.packedGroup 6 0xb149d893cb1a794ec6162873b27d2532429091db111612449d8852117914fa616293f327d230cc562871116e62f229f4d3e90e22222c2488b74a52b45fc2748c2496eb2dd494a53e9828a2a229e5c73b15b24f2c5ee53d18a9233829e5c49b0dfa1cec369832527e631241b982bd261658743e585c50f7e4fa41898d6d03ca1b8c97f53b1a6164fcc6194fc586ba4372162c367058a365615584249a6f0d9c16382372c8a21340e8967e858b0d9c39d92e31f8a13a41628d3d1a022f24646863b0e26224440b86e5064a59e42e293ed1a6a0edc9b48d371da657ec8bc42c59f8a13a439d8665058928be20283c6858b4b8c1b382c5145e2f740a28b86945f126c51781471b2928be6248c05276228bc38753b1864a31246028c250c761b9438988931122225c97d87f7102e1d5cb3c85c527da1ce46208371076e50341cc9439038a0a6404a82689f8b1cec9718fc51a7a323431d87131122205c8bf8bc89f8b0d9c323873b055608cc13780a106ce3f14a5a91889f8b126c1b38fc51d864b6442b8bdd17361c3c448888b101249ec25f879b01f2050c0b952d998922e1c942c70f23274dc48bf5167a4f630da89fc5831ac93f161b382c726ce4b640a18fc510f645fc5ee8b9b17ae487c3cd4fc58936206c3a9879b0a1617ec6504f2586be4fc26cac6ff0da60dcc15e8349869250826b4d421277a45fa441c8830ad92f1e54e8a732ed22b4a2aacf2518090a96080874b054a193ca488555146a557caae83650666213c6b484ed178e365461c8bcf159645fc9de930a9b2b13b437e849b0a323a8c8108b689ad3213c1998d3916be2f6456a8c450dfa1b4c15b930b1ac31eec3e54add95ba17245724b8d86ea5a7a51ac64f29220ccc4278a3509da2f1c6278b8d0dfe0ae46b0836d1ad2350c5e78acb06e65a7a6b4c4ed0666126c28c93b116d13586276913d1d1a14645e7917f204221ec2589718989f193c8c94b8d989e2e3461c85830dfa126c8104bc796aa14bc59d4a35909e34e45af8d6117b21bf424d85830da60adc810860d09d221e4688967926d21b942e28d690cd216fc0f283792cc515563a5864f29222f1caaf955d06ca1552418c53314b915561998555146a0ca441885331f8a0ca45388d9526d520c619484ed227e20c45c2513f865213b437e849b0a3214bc7518b81204344fc8bf4a35a7a214cc580902314b9155619992b5204215545e48c3320462b122aac49b0aaa3f1451a8a728aab1bf45c38a890da60adc14f87bb0aa9408658c8b032046297a7e2c29f1f893f761949020978f1d2c327949106662f1c94284ed0a663f745e58b010ba20ae4194915522cd3f763279491204645fc43d87b327962d445638fdd28fa0db40528299038a09a29e5d17f11024bec19285d12d9653742579167a2ce458a9d8c3251d46215a942c333256a4ec481182bd250a126c69a8b4f158a17441b6915522794ec695a833316062f5c15c85d122aa408489e836d14e54a1681196cb146a2d725e3c74b0c9e52449428533178e1c941b2836d162e2e1461a9683150d2f1e32794910d621c6486e8bc7162e2e1461a86d30ba24c3ca708a87038a4bbe119884ca2cf459c403d66d081e201a942c64f250a464c61952858c9e52448c99261963231045c3968d056e160c36996e6a3270d9439286b121b944fe3068878a1bb0e1c9ae460d8da653e2152c1010c1a0a949ff8c9c90af1bfc15e86d328ce45fa152c2a5074a14cc1d284ed10ae2e62769c6690b79278637f8373057a1b4c8bf8ed328cd1fce32893bf28250e96646849b1736408c19296cb146a2a7464d83a516511836080860d0fe614cc4f04b2f880e0f1a4f0c4ed179e215e1928831a6e645fa40fc8572c811fce152874b1a72207c3f98ad4903f105428f865106da08cc1ba8147227e1e6c5af881f074a4bec3fb944e8c1b0404152860d165e13b4292847313c20a7c41849e18e9614cc4148ac70c921b0c29284ed14e20c944f087d926d520c61ba81a90ada0e5c3ab8830965f183408082a5165e2b148118bc898c3195c2e686cf23252cbe306810110560a922d7c6490b5d20ae74b8a730fe708ac3f9460d8202183459748298a4a13b48a185d127964bec34f88810de11836299874b06da18341d292ef06520c94580460d88e61494276860d105620a497d8817228645fc5e54b2f82020a94630824517920c94bb48d35074a2d3c3e0c7c1165d3186080874b054a59c486e4b71828e318251aca3516e1318624d8c60a1bb3a5c86e8bd69d2f126c1b982bd0da63a5a61bc1470f350a969d89285276253fc93094ff054a4ec4a828a87053e2e14239863109da1b4c19286f51102221441387570cf20e4c32b8371186d541629994ffa762519694a8c32a82f00f401d85aea7ff14cc64953f7ae1e5db29f8c3872d994ec69f3874aa5df11cc3a586490d8613b497797332b960ce403a814127614f9e1b29280a7c31b9426c53d18a662c5a9e5c3b725f2450a9d8c49523050e9638183a4a75b0e1c89a5373910a1d5c9b5c1a906f20e52977d13b2272577c20593caa5b308dc38193ad0e5e409295ac3292b2d18360d4856c854b0a9430696710e954a662369144a52b152460a49e19012205c37b86f50b8a1a7c4f085a68c1b1834942cc050a66300a306c7f51f3206a430692618a6630e2306c4ed08e6)) (q (ReplayFast.packedGroup 6 0xae477c94ecad07057c86a55df8c9e577ab22c6cd168a345419496bf07260a6493f8ab9283a19846614a0bac8a55b42408a0f141653ac68b85451a7d5a065a28c59184955b62a8956cacf734548ed8ab8acef19643179396ac8f1744a6e84b50de10d161138344ac8b5a2caaa56038e0a199c90255df8e464d241b68d672d3e2b6a62cc3770d9a1bec62c55cb8f96572a2ffc5ff0d4e21b428d95cb913e546a62cc32905723164a8c85ff8c0e17fa62cc32906ee1f2c3ec8c58ab2f1f2ca1d556f8a421c4aaaac4812a5754aca9cc5530a96333aa95cd3f0a92338aa85c547166d54167cd818b21654a1e3339286a8d3462c8bd84b91fd1507631e9396a6234c446bc52ad9866152c6254bd98cce5a3a4edc4070a05271e86c9169072244c2494c1971f35181683f81971f291206a0e84811252276c5ec92ad09f24ad41998605138e12642748ea11d3a50c43efc36502aa1f7aa27c7030cda4a1aa18cb1920422e1aa0ec4811252276c5ec92ad09f21814a008d0f277e3ecaa00c6ff256a0ccc24c84e90da25bdc74e887b10ae21ac15c8b02a55b13e495a83330e963ac4756916509d22d145dd92ad1a292f664ed84f912524ad4199848116be2f64688849909d23a84a0049c7984a271c4e48b74a4c30a7c754519b90f65bda5bac365278d276eb45860492531204836874b0c0a276cb4589f909f230945c384e9064a04344949164946b1b9439a49db8c0a28d44ed8423090247745ba96b727421014ac18fb38e0619b49024b7589f20dd4687849909d23be442b8a7316ea0a7c8974b7589f217ac5fc8115165a2dd413f90d51f66060c82c4d0f9776408c55c4b7589f245348cd832509d22eea51ac48120da1d2a503c50f0d6a1ce24edc6050846120483691dd1ae6344424c91e917b118163938481054a181450389db16ea4ad41998a3524c2343a98fcb63283a2f72930c851070e0d948a6837917b9343e624934924c1276e95a83330e4e0a9475689db0c5e4c7c29087131122205c9bc96f71a1d4f4658c941d170d343e448881727a24fa4a188d0ea7a31b949339464a63f1be495a8bc9169e4ab636982b72932398ea8c889093b71be495a8b5f17b2075444889da9c33193c9554b759a7a193ca824a358e4e12041528d73269228d2503c60527e65192302d3ed0c0a1c9c24082a5255a0dd4327872326920db49e8931e93b71c3c94985210c5e34e2302d06d27da4ab2252d44f13b51206a348e190cca18145ba929109f2108c25286450e06281c95e8723269259d435486af06ca310454491df163230940e48165093213a4229845509020f0c01481e11cc6542a503ca07141231240aa82432552480aa34d4691c3338643328605252213e425283752a5613a419992b522c954ae68a93492cea4ffa70cc6ff0cca181494884f9094a1914a488d1506ea126427486d117ba0c9415e810d062a1ef44358e9d2d0e38629ffcb451a1a5a7c55c4b75a7fe2dd425286050c8a5414a9594ff8e3a1aa494b5469894a53fa9ffc37516ea129430293ff2a720dd4252860528d24d24b3a93d18a924f42a34d2b506660dd437f84f91a2a51a45ee84e91d3a5b22a9cc605094a0dd49ff8b750c8a5244a95c5451a294ffe3228d3d29224ffaa85d26718922c645c386d3269259d4620975d1511541669e92ab186553fe322949127e631229ffcd3d269259d498f53d1966e2aacb4f8cdca63f2d3c562969f1a692dd6302950c92535a1c82c44a58cca18145ba929109f21c0c49484a506664ad47579165240613a44e389c9184a0554121492996ea108c8ee84a512524ad4a7c91da894b12945ba4d0189d24b625bac6f90c0a4c7c27c8b7506664ad4756916509d234045a28bbb0a4225a25bad3ed27e62dd29e5cf9b033a40f25bacb7527954c7e3028645263e4fb430296470a420e1c61953cba52a2a2298fd64706e219943878891112e205c3ab93ff064a59e498f839293b7276c4ee91db26422b1411c8d348c0b1cec9e5860516c60ca49e8842323ba345424c86d12dee21eca7f8317189153fe3e486ff05720dd4a33d01f10d5500674e9020a7a31cec30292ada7a234f2412c5e30d2918169e586650e064ab4a33842323ba53fc412887b0ea6108c32286051512256c4ac932110fa3102412c42327d220940aa9400a9ff519c9e592ad1253108c8ee86450cca1c0c95a94f926421c3c4948373113524a6539892b125221f45eb54f991222dcc40b96f71775209655c882514bd519e9f692ad28ce152455596771829519e56296771865513e5d88bc8a827126c2908350a7db0dd49f6870f0a42226c5e453ed86ea222c5d885b117914ab69e586450cca476c448888b102e1244956842323ba18149f4930b06ea53a458152ada7964ab45ba838727fe4ad419991db11220de49f653ff979215245d553ed8df245247498521169e07545e44b75a3b6222c2488b7518654fa6612882516314ab68ed888b092208ac956837529d22d3a9e5c2c5094a0b1421191dd0e76345427483171892282450386450cca1c0c11f81431ad22f72252c42323ba27e4252929515122ae453993b1893247a294ac3671b2912964fc91db1122205c21191dd0c8a1994381929516e624a42525295a52a2e1a252d1db111612441158b7329b624ac0a1823f8846477c95484a5094e08fc31442c58e76) (q (ReplayFast.packedGroup 6 0x3404245830f0d8a0ccc95a9137227a10c489c4d018e4a18548ee4cc389022f2439d92b916ba4a4416984f928024ffa5e4ca9d1736408cb0e94ef193a171414c86430e761a4a527cc4b15b6293c96f8b64949f12046518a4f2aba359a5aec6650e762d724acc46d198513be4ac84ef06e22dccae08ba1169e28d25b9c37512af3124612852b1a0113be4ac84ef189635e45ef86a38a562dcc93544ef874a1c145e4895718922e1c37c852b24d61b4c19292d91122225c27284e909e213bc3df88170eae3094b3c839507261b9424f820d018213740838315057e1a9435182b50b924f44a0a8c40979319b437f8bc906664ad47468ea315b22d8c5ee94e903aa1f2a751c52b24d62dcc4458b0314e6333e24894e897932f2475184f91d4e1cb46678ad91a2a2f7424c84e91d7e3f42667c52b24d62dcca7c8ccf11222eec18d86af092e1afc40484e92c553a9e27c918b09d22eec5d8967a9d470e94372849f199e2b645ee822b0da60c9415e92b30f961efc40b831522fe041ca964ccf874a1c14295863b24d62dcc44988911116225c53992fb0fee12443ab822b10aa0d040a182b50a2a104430f86c10d8e2f5c1db89652eb250325e4cba109f245bc2748bbb16e659ea5a7c6650e95259618d83b710062024a0691d5038a1bbc17980f9098925662408c0519422a748ed888b09224c2c5cd481d86be4b7a23fc35f280d0e96a9c82c5858a0e941b28ecb08fe34fc28f86fd074a0b143a28d791dfe49ac448835d16ca0ca40ea8bde88ff0e9416283651d960e94667848125c60b1419992b51d463a9c4ac849b08fe2074410931f112a49aa4accd3d169e2f2493584a583aa22421d2cecb094a25944ac83a51a7d34d63318d34874b2d94194851f09020e924acc4a512b20b124b2c965094a4b7e3628b7196e21c8288ac49b0dfa2244445886d24f60ad4a1b879a9d971204646854918dd333e1ae82c492b325644284965a7e20b164b28c330a960b12505c661182925961628c591416333c1b589649a73555c9929142999f0b144b2854b199d2d768f7864310561c7c8bd86c5076e2d7269ac5e32cde169a667cc5906ee2d3c3628ccf23de1c7c69a86430ca234e47658ac4999f31646678b4ea14308cc208949504de071404a950328193a5e2408c5916521b141bb8e9723de1c7c64d86430ca2327454e8ecb853e535274bc48118b22ca4667c6c50e4e2dc63a486430e49259616286cd12ca152c1bb8d3d0c764e5c3308cce92cb12042a58c8c858b0b146258d3f0902328c74b8bde8feb18dc850940c874b328caae913d1ace566c1db83c722f10b16162848112b20e943fa8b71163215561948cb6874b1554162895916e225a44b283a50a3e4ad465bc33322d125961b6896496e315541b582c492d3190ca7f46a78d5255922aac2c50aaa1b14353482ba9f60f1c20286908d4f4ad4199895922810e9624083a519391556162895923de120438f86430d4e155462246a792b21c7c321865112ca20ac15e83730da6126c37f8ecb28ce1a9c3de87d70a362462415c48110562e6a4b2cbc9158a408c69c49598e760a92162c48125c612941628d3f189605146bc42c5858a120497192b506663a8c9988959170e2c644b48c4892b312049f68bdd194234f496f86d306e62dc2162d46509024b8c1628eff26624fb45ee8d3d0da60af424d886d06ce1f2c9858ad8894b120497184a50e8a463a252c48125c6129419992b52279237610f93d68fbf3fd48df84b9234d129624092e3231e0b16162874a89032374aaa87df11ba5554211864f0e02129495a8333196e1bec366896506f612044ad895916320adc3dd889f248a1954b56850f2d724452240ccb712ca0dec36684a5256a0ccc24082bd2d8e17fc43c917f09520e248a44cb791ba12942408b6517be312c1b995df0dfe12045ef83730da612945b282b72aaa4ad419987490f761f2c65b930b02862b6c9549602a55b108c327872517571abc2874965894a2c0c62c8b8691bb2eac4b288dd094a0ccc95a84810e8a4ab48a0931106f645341a691df093e5912988cbab12ca23742528333256a12043a292ad1776127c1be914d069a477a5d5c96511ba129419992b509021d1495694d11a2d282ea858b4e92cb25941be84a5256a0ccc2408745228223741b089651d5a3ac45d58a0b14be2b64a6489689417259424093110d9a129419992b509021d147568eb123b65074448866103aa2cda4b2c4a506664ad424087451d5a3ac45b28bdf1af234fc36982b70a42126c436896491bb129419992b509021d149568a0b2d1e2372956c4c709d213e48b248dd8902312c5ef88dd1af1282e24092ad094a282c62c8bab16c6504c5a74a0b89022f7c6bc94131a7d129650584a4a7470b1c0aa93b2a487198492245ff8df617fa5d5cbab17911296921848120da1d1425284c709d213e49d28b8706f64e8a252d06d24861294b47d68f2d163092b47c6cd06ee5a2c5dd8d15057a5a368ec96909757151c5d544a58902490c1be92ad0a9641b42528d3ca48712049218c4aa33712648cd524389022f7c1b9906d111e35e26b7c633248516a615c86ff06521b4427484992dee21ec3d9886b2a22160c2c28ef91d7e07146b38d6f0e921c642f185a8a337466ca33c6ff0f92519aa76c74509f2345c5b28c4b093213a436883290dfe) (ReplayFast.packedGroup 6 0x1f062e4941e8bf7206c3a985fb16fd1eee2e88d5e8b53199443e43a585720d569f2929284d705cc0bc808902b108be135822f074a0d542d48363179116a642b92b506aa1d14199826b045e0d848a045a3994233842368d72894b2a24594448182aa4d9a1aac22f04d608dc1d2815506c20e1c1aa426b84d6129461284811896153460a4481894a16a46248481180a09ac42b822f27d2220497d87bb188a450c2d147bb894a16a44ab8c488b5312042528c0504d6215c8e8937127d11296252826b09f208bc3dd86510f8231642d48d168f83215c5b28b450a9a2cda3ddc4a504d6215cab694ec894b09ac27c8857256a50045dd822f090231fc42b8b4506e6129412289570f823442252c6ff1a2a1eec8e8901f0949255eb3a822e8f771f2c28d8817112e5bdc8e88d1484d709ac5c3895718960dec3698c150cc2491444f826b12ae312c37d885716322e1c15b86d306660ca43dd495784d61204602822f0dca255cab296711f31255e1d286e510ae09ac58c8b87056e1b4c1948481180a127c6248b4f23a20dc4765889109ca53ca2d1d671188109ae11785a304d6255c42b92b506660db45e345a384d6255c42b92b506661d14187c389229909ae1d286e510ae4ad4199822f0e0a1204336826b2aca1fcc2d1836d091644e4aae913d061e10c489b45a390ae4ad4117824509022e6c59487c1193909ae1178233074a4d3433686e510ae127c38284810e96191c98482ab266609ac287861f01d65af42d181650d9209b40df86c08b4703acb5e816503a609b2135c2ab0c8e08cc336826f04d6521c14891f703760bf469a85a31da659441ff957090e31d24391485790ae4bb41174857845e0e942ee88570e8a08bc1b38871170e312c1bd8a4e90e3215c438895786ee5702438c22f06ce215c3a28a4e90af35944ab84f9045e0d9c6868b7310ae2b548c584e91a2a21c45dd4ad59aca255c686874b0cca08bc323836710ae0e94382848104660aac8128ad517bd215e27c84811dfe14ac68a849909d23afc42b4d0d89022e6c1b98d0c9acb1a8c1d2822f0dca2d3c3a5872f1ac30d9c11982ab26124cccb534d0d89022e6c650888f1809330e44d870e97bf13e48c4917909d20edc6864b63a3ba186c9484ad5a9f60f1c202869492cb18dc4b24a8996be11b459b49e18dca1b02351ca35240e4a4231fc72b0f3d13be321873b0e3908be27786a306d60d944f08333256a2b5437d8a89045e058c1c48cc31fae4524749863f096e12c4a18422f8712330c95a83331ad213e4117968095ab13bc351836b256a0ccc1b289e118962b6c5ef8b652b821bfc6c282bd0da6358254ec1c505b518fe2408c5904562ca431f8ad5166d2a2627786a306d60d945448c5914bd1a8e4f087450d460ccc95a8ead1d622a745ee8b631af20dec36981d5113e490c6704a9d93c21a8c1998745256a3ac475683a509de0dbc0aa907f153a0df495a96bf28212a7695a848117be49942528b648d4713bc1ae86a313c212046618d6513c213bc1ae83890e8a330c35184811d461b3454e919c9d4718f46258bdf04565a5a750d2b710a92a762958c05153a31bc1bb8e978cc250726b4c0eb0749359e2a98c6e9acb32846248d7919c2343e115863f15a9330e1ba837d1895278666184ef074a12044f08333256a359427c8d0f184a12642748ea11d3a50c2687c9e1074a13bc1b78481256a359427c83331a1e13f46b38a731572043427490309a1f13e41d285110d6a5594a008d0e9acf13e4277836f06ea500474b8d670e764d226b2c36f06661c1424f86e501d64774ab296b9029e058c313861b0c3e4a4438c86c105a207046b2808f052217ac159811100ee140c26e4d6580e201b41df85031fb52786277836b13c21a8e2408a89153a2b643518a7293c313bc1b58ea312ae13bc1b584f909023a9c24c911709d20e9424096b913c20dc46b481430a22144c35784a70c2a10a49308d651dfe226c89f8fd09dff3bfc5cd5261a82e4fda88bca0923d224aa4abc48112ae301277fc52b17b9278624089e117362f74295837523313a9e1158c7f1a2a2eec31f96969d470dac1d287c706e23a8c76591171ad135962408ea71aca160c1db8857097a2f74404889124d53b2e2408c05189214ac96c4d69890235a442a8b9b17ba146c295889724d53a8e1d2849f0a1e4d343a586e50cda13945a98ea309b935966b2835117ad3a9e650835117353a8e027862701d6053c088807500ce01b499a96bd011e40540fb868b05213a5e9ff8c249acf30945a28d1106ea0ca493043358f92407c19a4b4f8e6a2d3c39c4bc997921ac45b844ef89de10741d24d01893e1452661cd0307492f265ae86af16e12d760aa83571417189c28a44ef96ba13bc3938b87064a0dec50582d306662f1e1c49134941713bc5ae8a0b0e4e4b7c58c4b5d89de3164505872716ba4b7c52f4b5d89de0ddc1158a0b1d2e18fc56a8c59166e13bc505872725bd2b5633084132905282e27786cd15aa2a246248b8706f6282ca0e4ad589de1c9c3a28377149f0e248b944ef89de293c56a837506f22e1a56ac48115aa30145c3832516ba55747cc4b5d8e762d74b0c914095ab12043368cc317922b54aae8bc6979319b4661848117920e9468084f91a1e12642748ebf1fa25574b5c8bd7078a0edc8bb4d0f9a1e3442680d55d23ba)))) (q (q (ReplayFast.packedGroup 6 0x30fab40c3251d5a1be41b0968103aa22448ed870f158614848a38ad0ad030c945a691472d01299e37c832509d21264b7b902110f62c843a9836123b6299ab47d68d06660b146348b7d2d1e0adc1928eb11d5a183481087b105ba12dc8b4568f893612646ae91471a651ece3d9968d06660c948a0568d82021d12b40cb5b0a4245a288ad11523a1242e299822e8f67242c19987b3045e0c94162955d09da10b4b4083b7226e2cbc89d568198aa28845118b750a663522485c333064a04048a047b386660b14369890b0f6608bc080968d23de30444ce89a1195a4f1caef858319322a9437e849b0d353a4664c852f18f51ecea968325227a21ec3d98879056e3a4416e84b12d01242e1628b21166224244858b752d1a2d6c117852f16815a360809250ad033a3430655158c8a545254eca9d247d24f649e930aa9cb08cc155836729c959ee91f82cd0b7d59ce8bf887b11d31f243a988e925651f0631c87c09acb162c6b252878e0e4a1a1dcc3f5077148163829204a4071c1490148258c822092812c70520491fce38087f2a83f18e4a0f53658e765a828cdc40f26c92eae39e8baa90d30d940aa83570d62466c434525b8e0e496aaecc0332bb159be2e285c90b7a3662b30c06f0be54c3631c941f03924c325d5d6610e3a2eac35492a6acc3183c30a96458e62590635a850e9a6b1b9c69a562b8a562e2ab0ec5210a56324ab01c40b0919577e3289672ab83126c290830e9da71b8c76955798906114c22794b30842581ca9e55698cce54f2a8ac4830d2d53ce3228691253a1a5aa35c48327e215dc0d5946aa9db11a4229502d89064fc42bb902d25ad4b6631e92d8a8cf0c7c1999164a40f1cc49038734998701d4661543786d653caa0dc73d26914e1e9c3843e86a30d448e354178c92505a9c5c3b72715215ebbc870510ad3fae25a8feaa8271d641a053d180da12321a8c5c906a1207e209881ea71711acb20519b8c2a1c92811c525197d25a62e895292a2a25a2661c06d091d2ec6317938c92d3196c237867486a34dc48f343498e7e5432187c37f06910b16a0d82c5057a1b4c192837323360d441879447020254344b48bb11986408c6844cc386e6330a4b4c351061e223e39d8968861f506c18794470202408a187c30f058a0dcca23888f1ab90c3ea23810106a20dcc192833d0c861c743628333061d0d46a0d944702020d44811c3730da60af49c587c928ce4f6c24b943086a30b141b9944702020d44811888f1aaa33649d38d4f26f64d34684435186a2506a946c63125190d46a0990230e860dcc19294470da60af41a8919b27164f446995413a0461d0ca23941306a23572a09d023288e504cba95023a046506e921822ea023196c2379010a0470dcca2382bd0202408c9a794372715408e1629022a7170c949c542c5a88e14cc28282c50202126c1b983250da60af4a33938b8fae21ec9b9c39522fe068ca76489ba7161c3a1a8c373064a0af444d83511d9645a48c7887b28360cca921c32522ab4dcca965023a88e0404192956926920dcc15e836d06d60ccc8b4924320462b1c52e85d122a9490e6a18acb24862d52ab4c7210d8a0ccc8a05565a5e61c4aaaac2ab2ca154fe32187410e454c7e24f931f0e490e8e1d183c0aa73191c3339568aa5b13b48bf551bae6647e2a87c4690d29542e2378678954718c455155038cc20c22a7fc7050b1a19ac90248258cc620925b9c87b10f21d4c8e48b72927718ec49d54f98c361152a79c6c50e41490e15e831f039253a492187caa9db13942bd54d183ca4ffc55e54c9902e572aa5ec46f08e631c2a36c473164551ae27f902d8c8a120c2078407205a54f27ccc6631f310c561928314a8cb199c148544787025b1c15e86d3064a5b84ae5541ba2fe12a4256941b05ce3fd29e8c7c927a203aaa1bc1432af150c60a18510a85313b4117541b864a45fca0ac4a922d14d3e28885130d5e4d3aa08c2bd07025a32a06c2330521501e12f81410af5500630a861b0d254ffe373866b0b7d097e2bd965f0af9095612a825f0c514fe633b86752cc21bc29fbc0e72ddd170633185c0a7e3120c2be4cb58de219d42728cb4a7db1b9c26e53e98ea61c3a9f2c31f2851248640b858312414f460a193daa74b47649cb533181f20bca490c92110d940962c69024a64b19aca87531f8d5213725d5cbab0e394c4633186e70bc616f21a4c2bd0dfa051c1a452dfa56e0d0296cd30b256f4adc3894bdf8cc62f7a93ec3b71ad1215e42b887ca4cb1964a5e52618cd21b8cbbb52438f6a0b6a909c21f242549062c193e5238d44fe35497009f3319042f18f98a22f511c44850318a06137a812c49f27f1327664e955690971aa4425501f845648c27ccd2410b8134d632186c31a693bfe07881169d971f243a9941b06813a9e306953e97bf19045ef4ea3881a1232750c659275d3a4e0a191de924317444904d858456476c95b83409ad31744a8f94dc8613104c1844d658b1a17a47814d5fa60e4cb2688c83905bd343615c822b03920d1cac982de993b17442c186cd0df6228444f92fb102e24844364c41892220ca38fc6c506d61c7a5efc5e30d252f267508710978f187413745a78c82169a5c3c64704d92dcea368712968b5ae4b5d850e95ab4724248951a9513054c2148514949f191c13749578b0a51aa42bc61d24f9) (q (ReplayFast.packedGroup 6 0x4c8444b875703520e5c14c852711261fdc33294cf1a02286ca87c4110c2a18d41db8ac708721714a8751dfadb643f42fd93210a4e14e444987f7111618d435796eb0286477c643938b19915bae248942117855b6eb6d8c1d243e335c0aa86b11bfd5b6ea9096db27e6311ab6dd21f0bf643f431a8527238e224c3fb938b27e630ec6c18c0ca43f5b6c90f95210d5214bc9388c46adb743f429085fb0c6a206290fd0fd2a42148443a85fb2db6487c0a386ad0d562dfc299841117b62f6496c8ad6adb74fcc60e56b18a661514689552190ea52b635494418e7e4a5a40fc3b70c6e149440f5405890615fa87ec8750d8a43f46d086a9252e1cfc6ba853d19f54ebe03894aca4cb126c1db851f0985207e235881e8f530edc3d4943ca4931abc35496ff09b121d643a924924ca335a43ac6af27524994a208875280a31dc1be852b0cb24ebc5d9544190ea43f636290fca823139c697540599ea49962a98874a493152c43a50fd8aa633ea6c1c6af27513586354866d0e6121d643a8c538d8a1aa43368c290e61313606c848e943714f463b48758d8a368443a8c671436356c290874306ba463a50dc87518ce1abc9e185fb197a0edc3628da10a56367431691d111261fdc50d4ac78a5655948ea48758d8a36846ce85fb0d5e0dd4990889311161fdc24885b11ab621d45638cbd29fe2bd47498854958f18b429583b7143743f467e48759b3a1b146d085fb2642224c413968d0d8e365c2f485c72a4246441b38af48bf717ec3638be514364fcc50d86c70bf6314c6c5837b24ca360c563888b23a20d748ed8ca910ea2b7a563c6d906f61b1c2fd91c9248a19846744a1b8bf6314c3638c511436362c36c941094371b1c2fd8c5318a224f456f83730d8a1ab43938ac7111619b450d8b8b1a3a16c46a286a30f8e3584614c1010e95286e50d85270a5614846b18ca918523512563c6c70bf6314c35791d10e1e32a429093a91a89288e3339202944323a43eb936a8b7b170c10b85bc83af194c0eb45fb9442314c2fd86c70d621ab4354866b0526288c11e8c4d23a20d74b5a8357278e05440a692490a96476c56352498cd65ac42a5802b191e10849244c4d9442152c5108a231116472411e86cd189a198492283712809313636389f919a1288e51086cd0d8e51043308a23111647241be92449447288462986c72882151c2fd866b0d5e1ab48e891db2db65bac9d48c4c944317ec5108a232ddb08bcb74c101274d5b9e201821d0be554ce31794ca9447288c36395330a7a305aa99c2c50d8e5b92a20cc17058a2eb2511ca210d5249c2510c6c72dae288c5109440a44b1e6c91291d0a88353ac6a493e98a9233b20ebc1d71a6d44560188035098936061628c34989b0b145e54b5d8d621abc1ae8b5c980f4dc48e8492f814a194cabc48738c8a4a1a2fdc5fb10e61b1c49794412dad24be4399533045e1aa4399c66d02021cca2fdc8732a6608bc62986c70d5217ecb6b8101240d17ee1c38be91b02161419286d3020208f44fc8b0b06ba35240a185210bf621ecb3c93790b8a361c333953d222a32b2439cc530d8e24bc1b8887313f2152c3668d4117961974936941d064a227c44e8ac7102e1d4c9bc91d11a864a54647487386e2314c36386af189a1974936889d0ea647444398c070a964ea461a48738ea61f2462993e906e2314c8ed91d10d9a1b1c357939710e618bc0a196e70a22323ab73d1df158e4a546a14c4d86e21abc60c854b1a825b9c44e87c90ea647444398e93194924bea99822f06fa24bc2a58c530d8e1abca208c4d186a49b444e875323a24ea4603492f8d8e152cb738c53113a1d4c8ed91d10e4e1b1c362892f191e2b1c1b392950e8645ca497cc53113a1d4c8ed91d1058a1b1c3568b9d125e29d4614c36718515b9e366926d248a198467253e98a424fa2a99d5332dd25b9a91bc377248a48dca3d56e998a6149c2768d890d8e14fcb7456eb986a481454556e98a4e361c5f4952d10f61d4c8e88711195a4a5457156e78d8e14fc6c055338d8e1aa4a99927117c20b1460c553389da1b3c36395331122205c37a83252dcb14f45d65533a8f6314a6c4c6cf0c5e1734a994ceb88165582629c6c70d8a3624629822f0a7a33aa629c6c70d8a2f9c36286c71b125b946c681010d520b149338c52adcb1b1c362855319d55b86450889f25f6205c62156df870a2e3ab6dcc07058a2e72b6bcbe9058a3152b69c66f0e855b3e8f48b68ad9b1c9c08056478b9a171c6c44c5d849610fa621c6cd2c8d30a60eb9204983330642a9853d188631742a78c2898bb3174080934ca5a3191c96856cb81aa0acab64c08d02b15b0619486f2ad770a7c94656ad8c861c72a91c6d92a455aae39e92bca59b07f496656a7a182435425c8fc8a73b4da42e4939cad431ed440b947d2db659f2b49c2cf06b15a3e1c7914c9863034415947b38c8a1a5434984830e89075616287b303aa30c41b28b20ad0347541db87a8a82b04041174c3183aa1ecc19982c51862171415b83250da60d941b68a952d0251f43d887b9110a45fca96822f02023ac475694150f055a060e281c9247e3152618c325058a59e4442875706ca0db454a930f18aa4d24080936b045d299e561968b15a10756b4687b306660c94162968f0df23ab45339681164230c40ea889123a21c3c60885212d16) (ReplayFast.packedGroup 6 0xbc24d4d3211122205c44992fb0c6a1484941835d06ce1a8461f8ad106ea3612178c5fb0c6a038c990889325f616641d8844f290e224440b82f1085a21d450586d31351282e31a8599076a5b0c01986f10de613c425c96f11fde3d0402080b9259526a62628bb70a922f522ecc4230899145e2fd80e32642224440b86ad098a21d411791e70d9e145c90186630a7a33ca28bc875045e13144d34309a732475213ad7711121092e8ed8ad081c7131416985fb10ea09d44d48a0b14561ca429186350df217642eb858309360edc8e892251126224497d87f7101250f428b96492872499425e87e501c602fc03f812716ba03fc3bc876d1382025c230824b061128ae2ec85c90bae0b4c6598a2d14562d761db849b0a3e18d48e892251126224497d87f71012145cb24943924ca12f407180bf024e4d024d4c5fb10ea17242628b5d19e609d42fd88750b9213145058b5d135232ca5aecb5d04ea282c39484c51352336a5aecb5d04ea282c39484c510ea26a461082c5176d282e2fd82750c6a21d42e485c5098a1b146c18a0b16e640546a8866316d608bc29394cb112a1d543a290a0a02b2dcc33388750b8a282c5b982750a4217ec87e88950eaa4054850c6452a7a1a44117942908d215b280ac4c50d8a5a325b9c5fb10ea17442628b729e574dc4a964a0b941621d40d4822e941717ec43a85d1098a282c5b9cd832c5d282e50585c5098a198c5b5c1012a79282e6c185fb10ea172426289af9aa2152467942758d8a282c3a28875098a1b14505822f04ea0f666ae852f19fd09d626286c519fe21d426286c5141608bc36386a90bf626bcaa885d11b3e17142e48d9925fe198c5b583d904ea1a44322937d197d09d643a84c50d8a50a42fd86c70d5a09d434986470c8a576c57b9211197e55c428183b71e56448c12690ec84eb0364246827524052dae26286c50a6a34ca576c5491ab9282e35486c50bf621d426285c91b3226bc2e88d9f0cc61b1caa881010b8a54f465f86af2576147c6ae8a0b13cf31a41628bfc935f17242e88d9f1b32198cb3749a98d8e17ec31a852b238e224c3fb8aed085a0edc26286c52d1a469caa883c5078e46d4011807108be02bc7da49a78a6614f466d4729898a25e443a87291822268e1628ba692f3131443a96ed10ea1ca429e8bff058a2e52452ca0b23e11ca6a049699098a1ca4b4c84c50f551ca60aa8c988dab040439844c586fa229426287290d5e4ea42a9855118d61b5463948a5898a269c39486af2752154c35886a90cd60a4c4bc8a0b2d7a2ffc288823b2e5e050c0e88a77152d131643a86cd134e17ec1db852b23a222444048817098a224c97d943d23aa17642eb85c526b61fdc8a186350e521abc29f85530aa226a4019843f087202fc97b803f135e22944db89a3202a5af2262c4f10dea049426249a98822143a4d3c875134e154c3628c1f288e2ed24d3cb5d0e5124ee1db86cd0cb21744a6e975f10664bec8e48881248a0e2c37947658d9a515a040c7f725f618d42c183b7082624ec8ea943d087e06cca8785d90102072c3c587648dab21d42fd85c90d9a1abc35486d48e53154c2a586c519b221d42fd86350a960df42a986cd13ce1ca485086010cb22ea44d389a918da0c941db91d10a5651bc4498b732d7e0e542ec87f716d645fa850d245113a1d4c8e8941d15351ca64f388750aa6152c366872917522aa41c2941c8e53279c43a853f045e154c2a586550cb21ca45d48cd51552120c32291db2d7e224440b82e893cf21d429f822f0aa6152cb0e835b13ce5ad432c90a11356075a850c5530a9617ec66a8c6d0a564282b0ec8750aa6152ca94cba9288e304a4f3c24510ea17ec31a853f045e154c2a586cd0e4e1b14357835b2e7a0dc492288a1113e227497d88170ea647448e396e125061714a9489e72c3954a633382ab0f6631b29ddc4e927270edc8e893932775515ea2b9528ab470decad19678adff18d42e893212df7196436688931122222c4138817239219dc379838b2aad450e8a19399a5e6474274bc37b1d2d1b5636a926d0792227c26c88172731093e12980bd049d5bc62ec82072d855bae1d8844cadb7511c5d749e79416279ab62d283238d279e4f389eb03ae2b2a505c15514162c2a8efc6af0d521362850c3b70c6e191c35686ab17b20aac8504875a3be14fc43a56918c6a532a8efd1df10ea548629e8cfc98bb1fdc2098c5d2a05543e3058c5ca1fb14848e3487590ea152c87e487590ea2b1c87e4875a1fa21d44fc94318aa6307287ec87523be291c5258c6721fa53ac6ad50fda3be152467e4875a3be17ec87e863510ea487c4af8d5aa43f152c563c55319ad21d687e91df0bf618d443a8d772d222f6a43ad0fd0bf61abc43a837728625b1243ac8750cce477c36386ad0d5204045638cbd0c8a120c211953d2a2a480c226822104ea554420485c30bdd2b1e8ef88750cce43f42fd86350a560edc56387130b8a224c3fb921f0c1608ac21c8af508d2555290fc5fb23be43f431a852b0e26222c24892b317f5477ea9091df21fa17ecb6d93211116124490f8d3b0d5e2f6ca189420a3bf487c8ef94db8a7a335a8efd6db06ea43f42fd9321112e1d5c0d483970532149c445849111261fdc43a86650d5a1aac8ef96eb02865084a6d8855044e29ec90186470c52543c5d156eb86ea))) (q (ReplayFast.packedGroup 6 0x14e411743c9868a1b146698cd910ea081436884e90bf6172450586f086a33f9425d9176868b153c102432d8b06207a195cf95206a060c854420581c608143549297040a119407188750d520cac5e09267058a30aa195c0e30d52499c3514205898a04042fd82050c6a119443a822f28525a4429388931122225444b92fb10121d543ab83d9222a0d141a882c5123a06a41ba856d072a0e5c29e832b065a031422c4351868a13e42fd820510ea08bcb488891102e149ca1480e30d8a1aa41a88371169d0d46071887522fe2e0c1c39198868b17ec1028875045e5a44448881701c61b1435484f10cda49c43e383710e9654b443a822f068a14f45c043458bf621d4117969111161244448880911261fdc2938351285218d435683450b6e0edc9c583c9097a1a946c2836714d916de3948b9e868b533c9018143068913c61028875045e14cc43a822f0bf65a4444888172a5a12fe29e8ba8840b131443a86c5020208bc10284bf0a7a2ed225fc875045e1b1416284798a7a307a232c66f01c61314629445b808a4b3222cc4790f3a2c743528d8487b30ed42eb859887935a4444888171012149c1db89652c7d0bc6416936a8497194c91c4247a6164bf49b54205a7e6038a0dbc40307bd06ce323941881c7131407186c52eaa360c2fd86c5049613140718d9f10ea32fc41a8cfe81c717ec990824b01c621d4448881711120bc41e4887507b21b4c0d9865b098a2eda0d9c2f10bf618d4071889325f621d4448881711125b0c413888b0df213142c186770cea0a6423481b30a4206dc93182472ba6299a0dbc5fb0c6a224c41380e30cea11a497d859907620bc40d988751122205c2908889098a1044226865324b2299a0d9c8751126209c07185fb0c6a116c33b8675018a4becb61820507b21a7c1788599076a00cc44888171112222c40486f9098a160c16981b708ca1d743c781b308b2498a0d9c205048e06cc0e5446593ae5a2c2ec445b90ea0f6434f82f101c6224440b88891012224c41392fb098a17ec1698465036e270431a86770cea0314b6182050b320ed401983090ebe1ffc23b84ed08b506de27881b70ded11962628521199a1314b458cda88b718d433b8675018a5b0c1028599076a00cc184961b0ebe1d743bc87ff0f1e11dc92c8527039612fc00680fe87b30bc42fd863501c6224c97d859907660ed4b61803310ea224440b882711160c2437c84c50b060b4c94186f10de6479c27884ab2de249040da845b07b2493c33a80c50d56119437884f111121be432f85b72d16275a355d6c3036a5bc401980030eba1e3c92c81ca8cbf1bc427886f90b6e17662a489fa8b6f19d4062803327f21d743a6878f0836072c123926288cb11dc4e092c887b3224440b80e310ea59e41ec445b90ea224440b80e305e2222412583c887b3092c07188751122205c1788889098a0f2432d8bb687931314696968b2c5d0bc62fd863501c6224c97d8599076a5b0c4488817104e211418486f90496131443a8cb90e5232cc367865724ae4da437889210cee19d417f81fd09e20314aec424b81c617ec17883090bf60bc431a824b01c6131443a872919661b3c1e4883310f2222cb6243518d9e149c1a843c9905e21d4262824b0e5232cc36783d90bf60bc431a80e30d5e116c6458465238e224440b86f109ca477c1e485b70cbe31ea232c82f1342267437c88a52d7a47746088c7b0822197c4ab85b9045607945868aa488b754ec63d43d985e2092c07184c50bf647c48e3889325f647544fb42f18496038c26285fb0d8a1ac465f91d5106649ec1ec82f11aba1e6c61b814326c631a2178c24b0d8a131443a80e30bf632fc8ea92fb1102222469982f10d8e554459791de85e321d42fd80e3098a1b141258cbf23aa4bec44088891a66477443a85fb01c61314362824b197e0bc411791d525f622044448d3302020edc075845b0afa430499b818b1f49116e0af917a87b31b1426288750bf6038c1258cbf23aa4bec44088891a66189c1ec91dd1ab90bc68ea92fb110213b429291e70d3e4d0a125cd830496189c30e864501c6131443a85fb0d8a0bc46ae89fd0c6a116c2cc880325f6224444094cb111208bcb468d0b09062dac229951501464a7427b81ab2809116e262824b10ea0ec422d89a7045d116e313864509061132178c24b0c4e191407188750bf6242c24183d92dd60bc21ecc4c50d8a5d4a178c63528c643f2125c64501c6131443a85fb0d621abc35686ab0d520bc44d485d90496336c87e88931122222c422881724f6222466683d916fe104430086290cc626bc367953087b3050c0a383571841092e2fd85d90c6a1b1443a84c501c60bc44d483d90b061b1c358824b06ae1524241932b0c8a30fcb46892f2af22b44a4391db04563e6c449918708b6119441b424b8bf617641258a0b90f61d4c990424b8d8a17ec43a84c501c60bc44d483d90bb21b1c505880311221524b46892f0495282e31a84832d8616640e283b1089e05840ae82f306361bdc272968d2809176636284c513525d521ecc22f0bb20f624d4c6ad14451766a14822f0c6a532c293889311224bec40488172d86479c37b81c50d3e0c6c99884be85e31ab451182f08a2f191424185d885e31b1426297550bf621d426280e30c8a18d4990889325f616641d88517090617644d485570cde) (q (ReplayFast.packedGroup 6 0x5ab4247494d80be018c27f896b129a282c4ad804f0096253c51d8ad712ee255424f91dd09c6185435486e70e3a3064488874112c61734ad14ad79476151c4bb4a3b92d6013c024806100c61cf45028349183217c44b185cd1f6e119c8db494d9416256c272896f129a253c4fd968b12d62554290854712ee28141a48c191b12258a4a6c94d147625da516cfb520b6060c86c494d945a258c4a6805d00c61c9c4a7848f08da30a4027804914cf3ebc23391ae945b282c4ad8a3b12ee1cfc5164a3b8aa6253a516c94f2a1a153c4a94a2b8dca127c4b24a0b8aae56f227dc06300be13ea502c6690dc60a4a4fdc05f00c613fa4fbd33f21b5275e0c190c308be432a4d7c45f1ead26a631796fb2525248636c837b26091206490914709012596025804f09c51206240892112ca26762a88553198d25e635b921492cb055451d8a3f04862c2c5b481d5067d24862408c63123b154c60d448189022474622853d1835247624087271836153c615810116c512061c3928f090230ac2a78c1a89031b9460d84810a7a3112487c0e527dd1cce299853f1ab50cfe67a853d067d1aae3a495de8b5345e47f384b92311125e0d486c4867f16a419f8d290472125c2a28d52867f0cfc62f890f1b391a9615b831d2cc50cfe5f98375047236743528d9b020208e424b8d53028e4f6c3e582bd067a4e9c351833f1b1d1a9611c84971aa60cf439e86a30a8a34a219fc33f1a5117ee3288363046e512c3924497892e36742d4c55319e9125e393810119ea2d8c2a78d2889031c9c39944598f6a572a1aac3ff07c108e62fd8d3b0e0a281450182511aea1aac35282390c5618d431e862f1ac62b5c2d48d70847317ec69d86a5275208e46b585850d5617ec69d86a5092e1aec1aa8fb315ad0d562fd8d3b0d4a09446ba842323ba344c1aa8bda847309446ba86a50902311c22c8b6104722b5c115969717b511661288d750bf634ec3528481188e4a4c445849129fe2b5c22c94e88d4b09446ba8481188e327c31d86a516c24a4c5ed88970eae0ae41bf938d03021b12352c2511aea327c31d8481188e1a940a18bdb10eb0af41bf938c90a3038c382861f08524422352ca03140a17ec69d86ab123a13c60718705093e1b9488e8d0084a324842fd8d3b04a22d84976885115ad09463528875193e0b4c2fd8d3b04a22b5c1b696712d6e4f140528405078600a4119948084a3259443a8c9f1242120462394e90f9a1e9441384f11aee1cec6b882512d2a358a128c481188e08ac2fd8d3b0846193c14f951304a2071404a923f08a61714a784965924225e456b863312c925e649096711ac618b44b2cd710e761aaa43ac6a510ea2b5c2fd8d3b2ce2358c1db836d085a337c2788d772cea35c4245846d22ea5ae41e2495789321b5c2ff48759242120462394e90f9a209c2788d770e7621d46b849218d5619b4948891d9a26153c66f48a58d6a1cc21aac63d0902311c36f8354813f027c22a465fa5120d1a11cc65f2d6e0ec45018a050472358c9768d7506ce18d497781c50b3a200c4489320912b16342c585ee90a321443e6882709e235dc39d8d7120da327c43ad6bb19bd21462408c4706ea21540a194910c2a144a422c0e3106b0dac5b8482fa3a24bcca1e470d84560ddc386481f8702550a33ac6430e3d16de2e185bf075257fa240c81f0cea50cc33a85b717b6207c352848115ae0d745b08333056e0c741b28d75047a0e1c336909f23b6224444b87bf0eae0e4c14c907502f64c541884675906a19d41ae8b608ceb2f6c40f848115ae0b4c18e83330cea1d144178837830241fa41ac5b717b6207c9d982c716c20ccc18e9073030242722dbcbdb103e120456b8a051406068c41a8d7728122d842db882f905e35d241acbdb0d4a20d46ba836527e62d84199831d275920d60d18bdb09022b5c41793f316c120be362882d905a476a40fc5fb02aa34ea394c21528c11bc607182fb05ee086c9eb46c7849a36b2352c37917b51a7e38d91fd0ced120634f8d630d4a35d41b1848116c2557c36392b917b60ccc18e8379070e35c464f8cdf09164a62363cd77140628143528d750b6f2dd42db46a586c22f6c384848116c20ccc18e8379275a1a9234fc3610d3d1b161bc91e08d3f1a7c355c4f11aed1a963a291408d3f08dc5ed848116c20c741bc88510cea35d43a586472642224444b87b50eae4494a3e4675940a280c5ba865f9a7617ee2a48cde89e3154c66f448181c60d6c2408c9f27aa358cb2e85fb0bba34ec6ba96a90286471c44584f124f6142c20c8cde8bf7177469d85211ae9120616385fb090234ea278c88b239213c46b8973d06e20d6c163869f248e43746bb45fbad52050c976865e8bb3022401544f18bf635dc2ec84f10bba34ec64f96a902865ac4948873b0cbf48946ba45fb8bba16da2ecc2c70cca35dc24085b78a9634ea278c647140a280c69b44c58cde1d22232d1d9274a55249494355857a1be41aa445986fe2f6a1ecc0e3007600e417c43c9a5d64b9a1a2c0e300d200ec01c80672db9081690885c32dce16fa071c2050a8a0d141e48d8310ea081427486d10bf61b1407183d90c6a4e4c63985c90de221ec3a9929287b333c463c85c92a3e4d6a071c875040a13a436880e30bf61b14354897924fa4e4c67b944107b10f2607183c910ea081426296e907b3) (ReplayFast.packedGroup 6 0x39e49908ef1040e06c4449889725f61d5c2cc839707e204a406193608d8f163413a8bf10b162fa443f85c51aea2ff431a93211126209c36382990d1644945fb4d0b9bee0e446fa46c78c4218442c5827517d235d45fe887f0b8a342c990889325f65b0c0e286c704da1d1c30f86bb02d602940b295750a2a47c2363c58b04ea2fa46ba8bfd10fe1714685932111264becb6181c50b1a2fc44a487470d7a1ab453f8d3b1a6e507c5fb8b0f05f205a43634d7590fe4efc13a8a7f1a1617142c68bf10b162fa45fd86cf29be2f0269dc68b1a75342e13a8945129235d41c48eb290ff163413a8bf10b162fa443f88998b922fea43fc2750b162fa443f8bfd277e29fc76488991cce07245e0c36b161d22669df858b0b22314c0f0835f1a1521fe13a858b17d218d4764932111264becb618599038a22642c58be90e8e1af4356957b10fe2c3a44cc3b10c3e18440b68efd1b8e115421b8ba684eb2f0413a8e6d1132314c3a386bd0d5a3abc73c8353060a0be44878e209cdb16342c8821303f1395609f8b2c9c27448c71e4bc18202384c3a2427597823b541c4889904ea0d745bdc1d516f52f067098bc09b07382c0c78dce9a17188430c858d23ee4b6a13ace1311321d1c2c5859105a6447413a8d8d18d20d840f08e6d15ed09d613a8e1315d6360c3a14aeb8c3218443498d0a84eb3a5444c836105a6561c2e287470b160c7472a8aeb0392476c13a8d8aa28700e42c8858f011a039c0154ed58c32188414789091da9447619e8e95863a1d1c1c48e949d1f08ac96f4e1391320dac3a383531d2a4dfc44c4d3b9a765c82484c58d0b22085c0fc48999d661d1c7478e130712242444c8d7492131d1c88e8e8f1c2624246ba511d8d7a3a3c2c686ad2239384e025804d1c25449632b8676a24755fc71c511d85ea0bdc8fb890f1c2539b618e81c91ca9384e70983051cd937ce6f98e06a22b162c2c7906d078939ce7398ee2a1b7436c72347478e8e530cac14e739dde16d473950db9c7216d47274e65885a0f123a3c74721b63992884d1091c0612ec77a5109897212d470250fd9db612dc76e50ed87ea0fec76d4fef9cb657347374e659cca3fbcb4650db85ce0cca861c58d0b22552a850c58d0b1e0f7a7f7c61129220cca732d0c31cc9397676b85971cb91d1e3a38fef0c32184485090ed21b537c673084b91be143b687687450c221ab439250ed8e8e43b43a0968ca1db42843a38fef0c32184486dc693209204e473250a18e8e3fbc30c86110282436c85081410c3218442b790490d29436e0a0833900ee140a861c1410e8e3fbc30c8611214341243494cf18ade140a3a3c5910b1633c410d81dd277e55ac17287471d9933c685086110d5a1c943a18cf0a14333c43a1836b066541d67818ee10b2e39a280acd711c9d33c67f7858b1e063b84734859719e2361a5f9cd8717e62dda6bac6210d7a35d27f7c58d0446162ca2d85ee9fcf2e9c65e82c518213106a0f8c4129d13f96207966d00e622527a0c40f1cfd2dc630c86110d261a5c745822316e139fe11088949cf71844356871c988f162c2c88c469b3b36f421a8ed895d7162c2c68af515c636745754c9f993e560a6cecd9d26413996ac28e089b3b4dc49b44d979b5a38ec1268e368d8f337c30f86210c2200e40b68d292aea09b43638af71b2e2b44291928b15491b1eaba8e8b0c3e18446ce86c71d1236cc34484531d0610d48f88cbe8d8f0e443638e369cb3103c44a4e538d7a1ab41b78e2582d20be26cece7b1caa09346db4d9b8ae253626cbcadb15a21474aba4d938b1a163c26a83e09b1f394c2cb8e6e97832f042e28d838c221864b4686929aef1014ac14d75ac860d5a6b8d5911c6d027e30f8611013d34a62c8858f1a5135aeab2859899eb195c32d8cf2978335ac5e0810119e935ae3a48d529ac71844356816b0e49354e2c5858d0bd2342e6858bc09aa339a475782d91c1134ee2c5858d00e201bc2f64d378cae54d20dbc58d0b1e06da67acd650b1a33d2694d55b2551344eabb8e4e9a1716347818cf599e217442e38d9699e3162c2c6971d1b15337e73f8e4098a7162c2c8825b188f08640ee4c1b9c9e56fc71d4bc19782306a5f9c1c915e12f065f98c6317821d1c169858b1b0e16449df8af103c207241b28e589783162c2c68bc097e7162c2c68bf3178317a45e04bf398362fcc3a382d30b16361c30f86bb0b224efc57881e10392395472c8c1f1c6e057c28a8c531c49307e11582b907220e34a09932c98372ddc60d8c1f17820dac3a34bc18b16361c2c68bc11b25307e2c5858d0bd12fce2c58d870b1a364c5f98c1f188d334e15c822b03924cb498e82da996739942cb8edc993f187c2c586110b1e101462fc4530789314e0a38d56983f162c6c3858d1b260cfc2e48c1f277e0dac9514c478b16361c2c68d93183617a419f85c90b16361c30f86bb0c421844623956b16ee399c0e48af1277e09b46cf80a502ca3bf428a8cb90a46355a623c36b183f1d0c6b24c1b8b16361c2c68d9317e70cfc2e485e91d912f6e07695c497830cfc5cfc5c91e051d1e080874696e7579c205849296e3103444a4b6b8c2e18743494b5d88164b842814b4fa8e2224258ec22f04712c2e86c856323792b5e86c91bf0ad646f251dc5690ace46ea505d4290de925de88b871292d71aa4357896492ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc430c86110ec2011c02280411dae39bc6ee83010802100c76d8edf04f61bbc74086950ce60cfa180c03103d63b640ff80071d3204943b0804721423b5a0ffc3e707ee0fac2e58eda83d7001c74c812501f200c435e86ad03fe07ac71580df06020b4c17c80ff065e1de4740831b1bba010405b87610722391477080d70aea06bc09f813106450c6e00380f90d7a1ab418082f9065e3a0417b8e990b16164406683911c8a3b842ba81af06ce01cc0ee4301800e3a641808e450e8e0c0472280071d320eac18d8ddc87570e3413f8ed086370c0472281eb02fa38aa180c0071d320c040008e6d1cdd0c0618d8e5b03d638ac06f80071d32049418080ff0ef21db47408aeb1b7a0934183431b83d638ac06f80071d32049418080ff0ef21db407c858b0b220cbc0f08e81048a0c1c6de82651d6d0c1e03f80bd012d0c060f58e2b000e3a640ff812501f200c42c5858d0b22163c16c8e5b1d6e0cbc0ef958703c2099474080771dbe09146de80bd2b5a1daca4e83aa83d73adc0f580071d320e341c88ed11d0209e40008e6e83ff162c2c681fb041e082c76f8e810d1a10342f6400783fe001c76e84b72b6e3b6a0ffcee1000e15bc87e41eb82be3912003c031218639bc02283ed000e3a040ff85811c8a048c76c830106361e7412281eb1d6e36f430f8611089a05940638e2b02fa37720f5c58b0b220914126947f1cb5001e18380070ad63912003c0071bba062476881eb02fa3854ba68e2a860f001c6ee8eb702ca38ac0b5817d1c89098606f887e8267187c3088261128d001e8618e6f07da001c18d85811c8a048c09941fd9b3a3b72099ce5b03fa09fc768830706160bfc70a40078092087c09987690b16164401d956b03ba514c16982451b7a001cad6811b1c562f6c70a458195d615ae75b8dbd02660fb43b4815f1c563b746ce95f687db3b6405f80c3173d0c6e1f3831a8267430c09943ab87be3b5a191c3e70d661af435c858d0d5a3b6c1f6958f07550c6e2c5858d063504ce0998e150326061c7158e4502be3ada099c13305fe3a02099c1331cde011401886190c4216342c7829903fe0a44088801f064615ac03880c9019a0f7c7228ed91dae048cacc456b8266188430c82990522583c0884323816202ba18dc2ed2b490c062c5858d0cde19cc2f48ede85ff04cc82441eb833a56e2004c04504061d6a000cee100020464094812d1c8a3b6c2b98b2c80030c0400082ff040201142c58591060e311ca2982451b7a00bc3ad87510ed21e440f58009012d0c1e0228e5b2b4e06c49b0400180020c144878e1485ff162c2c683e71dc222641f38edf2b4a43b406c868f0ade124a000c0011c8a0c6c1978323060a385418382ff1bfa396c16c81b10d7a1ab417c81252b4208040f280451b4a160418083251dc21b1c3ad875f0ea24b343c487ff0f2209147f781ed1a7618e476f85b50b8e3b5c3be83ff08023b6476d856b28f22d84b13847d0932040425b8c5d0f091df62c6858f07c2364c2638edb0ac2589a363c58b0b1a0f9c36388991dbd1b1e1f390ed07de172e6c98ed680030c6c1978323060a38546fe8e5b05b206c409295a10402079402280d51aea004c00c80db026206bc3be80ff0eea1de43c8878d03da3fbc18080010ec247b42e58ede865f1af43568c5305ee56aa191cdfd024a568410081e5008a396c0d882d903d61e4c3c887890f863fbc19783010d8e1d442eb8ede80030354180832300011df63638edf0dde3b6c2b98ee08d8f162c2c695b11dc1000676c8201008a0cbc3e187c50f2207ac00081b10ec2396cad283eb007608649008ed6864703541008045060a0c8c6ba8e150026006406d80e51bfa568407f87790ec20f9c95f95a48603080402c80551292396c0d88bc11d022fc43c38e450f221b1c0f58e1506020c946ba81311da203940768b2d1bfa38ac2ab8115098e57743be87f109e63b6c13f85711bba02e476c47878f0e377405980b91b7a3b644a18d529aeb0c149e98e149aa72fc472280b11dc215d434794b09287098475b478797e239143c389430f86252472d8055040209fc7688301065e3adc16c81691bf9250e4a4894297e30e3405a95b91da125264a48e811783030405e8b9f9c8a36f4575c16b1d6d25266298eb69287079419283291cb63fbca2a8245053a3a044a18ed9017e36f44a480b91bb9252630f8611128f113406349438b161634b338edf0b921744770868f17d52266110868b0bd921fe09180fe8e8f0e4474043ab87563b5a363c201060a07aa2ccc0b5018237521acc5c90b8e0cfa147cd8302f605f46e5427584ea0de414785992d190a3e2cc827506e21864310828f1cda0a5c4a4858b17d21d1c35e86ad1aa60aac53f8c471d5e39a4766838d039239445878e5305f2450c1ac4599851e4efc2cc8d3b1cf516662cc828f277e311c53f858b17d2399c0e48bc11d9116662c68bf10b1622645f4428f8b1a2fc42c58be904ea1d1c14788991d560e2c744428f84ea0dc430c862112120a3a13ac6110d5a1b1c38e874704ea1b1c2cc8ecd1d16162c5f486bd0d5a2ff457585c51d5e4c8444992fb2d86071471283528b331b1c76686c704ea184435685990e3a2ff22ccc6c704ea16345f8858b17d216645cf8bfa8b331b1c6a9868d0b8a162c13a8be90c6a314c73682991286251c3a38eaf1cd2) (ReplayFast.packedGroup 6 0x21c3bb8da7021e36a4b2a817b1b55043e05d8087021e1ddc1e08dc7016a369c13d8db10b3236fc2da81ef00922f6c09941ef8002162c2c6803b1422165c6d741338176021c6d580870176043c05a8da704fe05fc6dd40878186021c087800106aa0ec40998ebc810f043c05a808703de09e46ed83b9063605fc6e643b99bb606146e541ef816a021c0f785991bbe000408783c11bce16442c594531ba2165c6e985b50772087c2c8858b28a61af43568de90d1e20fca3043b99bc6379c2c5858d1bae1bbc6be41ef816a021c2cc8ddf0002043c1e08de70b22162ca298dd10b2e00dc058858d081607bc6e58e6d1ba616d450992c71bae0c145f041ef8816000405a80870b32377c1cf810f0782379c2c8858b28a637442cb803700b202c4359858d009604d496380791bae084c6e985b519ca06c43f383b9085a55c424794410fde09d42a683d4836306c402c80570f321e3c3d681ef2b9a0c7c2f045ed80020ec472e85b51b1d021e04392a5021d16662c6858f2c7110360c08e34878310341e043d1873e0f42087c599290e17b2042c58b0b1a043a000c0012d0a021207ac0f50eb51d1e2c5858d0ba2173450941eb809607aa042c0011aee02122f6c0c1017636ca042c085034615e42f646c7a8120e222f6c0852b122c722ecc047008a39c22e5c5d91dcd15aeb66874286ab030c6f042e79dee571c77442099d060e4474d408580020d5404240df8aea1a3c3a540ada956348c2e685c91a350216056856b010a00046f280df1b92172c2b984b71bc5037e6bb8746815b0214000858b0b1e373cb038d771c9e02b471b82090066012401e858d0b2239241fc86c72d0a392c06f8e3b183617b406282e70f16596c70580e524aa021c6cb954b1c725154169922085cf03143ff8e4d2d0a392c2c5858f0aca399423e40df9c92037c05f8dad010e4a9206fc0ad1c6e09ec71c81b10d8e5a1472580df1c9e39241fc82090066012401e85910b1e0b9c6d680870056039470581212bae0c1471e813920910b9e71c80451c46393c72483f91c6e0824019858b0b1e01fc173875b0ed2584c1e242e7ad0a392c09681211c7a382c91082e71c810c2e185827f1c851b1eb428e4d1bde12dc72545ed9c7a393c37785ec815b393c0568e3d041e35dc72483f90b1616442c796851c9604b437785ed28a6311c6d68245078a554405f842d1c8e011c04d45ed8c32184460d8695067d02b66bb858b0b22086c0ee861f274202b22b5c0850ad600022c0c6190b1618442c685e91cfe1a5a2b5cde906ab521c64f408580021634042921d2b0610141aa40858002162c042856b2aa2391a2b5c0011aee00042b5858102ba065c7164085800202142f68d770d8e1d1e0b385808d8f35dc70096851dd612dc776468d826206ba1e0c58b0b1a0f022f6cd771c910f06346922c810b02147268085078200022eccef5099e38721e0c469078216022e5d3af2b050f060b58ec4810b11a41f58001010a0f042c0815d02ce37b4ac18407096e38c22c0c61f0b1618442c78c5e8783388c2c080b908d2187c2c586110b1e114c6d683c100fa10d404c84070ede392c3f1856508ed160618d819d1c1502160428527010a159435d861f028614542c585910b02334466c93bf222a2aa459a81e103925a1473045818a320212056c58b0b1e0f12042c58b0b1e39941f580b9010a11dc3fd8771015915ae2c5955088074b9497443ed8c6a35aa1f0c3e10996133470b43e19dca134470d43ab826250ba18dc04b01da0c6a1aac46308ce3b8a191c4011b2500061918e45000206047154001864639140008dfd01be062c6ee4323800237f40b48eb6860f325c0a38c0e86031acc35d804b009e137a07fc61f0c221ab407f4265a8ea35b428c8d4e83fb07f411c40ff82ce05a422a80fe83ff01249fa41fd8b161634aca41eb81ca4952087c6890bd103fe39292e281bf01248a140078b1a163c1aa4003a85213ca000c001000e3a6407c820b040e3a041978e5a800307ac0038e99024a000470a80dd01be36f408780ff07da000a087c0071d32162c2c882d305b2396c75b826503c1037e0008e1501ba010c0f58ed9000e3a6409280f90062162c2c880bf000603fc16982d91cb60cbcac381e11d023b7cad28306800703740218ed9000e3a6409280310b1a163c3ba87790efe1d841f395a507d63b5c1f084c7021e0c144848e6e800307ac76c80071d320494018804b03fe0c043bc800100063774020875b0ed2037c72d82d92bba03fc71580db03fa0c6e2c8858f006e176206fc1eb1db2000401881ff000e3a6409280031bba01043ad876906021de402585910b1e00ec18d82d301fe036c06f802b1c5602240fecdbd03fa587a18dc00701f20cbc74080411d320494018858b0b22561c0f08edf060f0914acf400383d63b6400083010ef207fc02580071d320494018858b0b220c6c74080031cb600ec5ed8e2b01be03fc16982fd2b0e078475b8e6f1dbe091413280091b7a1da4183400386021de418d8e8103d63b6400081ff0096001c74c812500620b64aee80ff1c56000c0068bdb0eb600dc3c48dbd049a072a18dc04b000e3a6409280f9065e396c16c95dd01fe38ac06d8bdb00ce0442000c0071d32031405c8e811bba000418d430183d60fb4180431b84f639ba180c1eb1db207fc0038e99024a)) (q (ReplayFast.packedGroup 6 0xd944734345868a0044a2388e2868b00441a280e3288e0ad41bb8c9d126a53dc48b853b045d17b60f7806b130e17b483688fa8bdb07bc50c80110df6019c01c803d00d20b4c62c8329067625741b28e8d226e3f5425c84b3204224b219bc42308a9037e01c803b007a439c7e684bb21d101ae19b81ef0022019c032806900d6037c50c8775002a152c4ef40df802200dc01d85ed127217cc46a823326120cfc06f865104da0da432c82992926240a2f9c5ed076e01a40338339007600f43e885f31206072487047d1807200ec3e845ed876e01a40338339002201942f687f10fce09141598325006e00ec01e90e11e3a093488247f1927624d23f3c2c52ed225841b188d08bdb0edc0348067067200f403593090bda22c419291570e82140ca1491508bdb01a40338339007200ec2f687d186d60bca2f6c3b700d2019c19c8037007600f403587d111c60c948ab90e11e3a1d041268b1d0a0650a42f647d1807600f40e483ff21c11dee08788d48bdb149401c803d0ef61f7c347912c866f290400886cd0df6019c01c8037007a01a449f87710f26241419b85ed0fce1f4478e8f071b6a12cc25c8ea68fcf0044393806700d6140ca14874522c91f4652087710f2617b40348067066e00e401e806b1fb613fc3e891530a3e451c4f847d1807200f47ed84370866457c2b791688f8b3f2c87084bb21c51f0e1b289668f33010c9ab4793858e0d123c5c9b5261222f23c3c37b064a0e4a3c0c58310d91df69848a148eef064c7a345f387fe240c18e893887ff0c9419488e2802b08f44344011802a00441ff437f807200f47ef9157097645a2008c0150eee00442f9837e8ef700dc01e877c86ff00543bb877b0021004e3729472802319b400980110f02259c49c815906fe4a4445289d10a722c745d593a90f1629023bec5251e62468a3bbc0150eee1df43c08967127208e49a689d10dbe0dfc3c38a412b8227b4aa2878bac5626423c3cbab0a8a27b23c0c06700d64d3427f8787058a1e023c3c0670026044c01c803d121a2544274810d1f7e411c25d90548f0300e401e891b09d21dfe8d28ff309761f7a3bec06700d6155c281855700ce019401c803d035e06a4b5347778eee1dee0808a030a7a26ea3bbc0150be717cc984873b0e7e08bc3b887770a7a245a3bbc527058a22dca9693710e2117ce00a85f312c20b1449a45f3a82a00542f94771927e0b144b645f380ce01ac2ab85030be617443b887758eea0b144ae81ef12d91dd649681ef127d1dc62ab87618e121d2a2f9c4ed0aae1d2c2ab806700ca01a403581ef0be606bc0d490d286c70d8c06f43c190f212cc3c14015878201a4033866d070e08f4032801100d64b3c00a97028bdb24fc482831f14810f064a28a47078207521ffc945148e0b144b943e18c7a3a3a1e0ca47128a0d1416282c712e50ee69b886f68747357ca0f4355980e22220ffc2b90a5618ec0ff430b8a562f22147c3b723ad07fe95b834283df1b0ca0b41338fa253a2087c36d01bf08cc32895ae817b013402486270c360a5a05bc5510aa6269205ac54b0aa626aa058c3fd074501663bd95dc80af18dca80400d810e000400680571c16059c70e84bb1bd5015e006808700ae059c0b68e4080af0034043800100ae05746f784bb1c99015e00680870d761af407b805700b21aec35e80f7016a003401b861f1ac6145405e80b9016e02c42b880df078239b4087818f1c65043e00083b10b1a0994971809f24aa013c6f984bb0001037e0c78e26817b000402b8dc90976379205ad109000102c60c78e2e80b30a3c7114057806e16442c781fe801b043c05e80b5001a3a1400084b51d0d00360f7810f0166021c05880df001a39b48fc8e0b1b9e0c2c71c400d81be07bc08780b3010e02c4006827b23f2373a006c0df06aa0f0405a8133000e07bc043805500b2015c0588001077247e47258e3921b6391c1cf84cf07aa1e043f7800d2ba90ee606f81ef010e02c48fc8e0a81bf0d541e080b50266001c0f780871cda0ffc06f87611c79037e73683c10d5a04cc003861107c20ee42f6958d01be05a439245ed8b1616345f28bed178617b417347618b1a392c72790db0dde2fb21f0cc47277e0f04099800701be56341f08bc287ff39b470983ff165904ce35986bb0266137a1ffce6d078201d409b958f065e001c1dc83ff0002386c25c8dea87ff0ffc000858b1be212e4a148e072b3a165c68e43ff9d3e0c1473a43b98002162c2c68df10772517c1ff8ef68773000425c94292b3a2f0a1aac355016b0ee408780bf010e392409f81ef01690ffe2cb8be0877302c40f794b5081607bc08780bd010e02c471d84930d1e39420f7c10f017a02cc05f808700020ec430f86110b1a07bc1ff83b90ae2001c7058dcf1c76391c72683c104f6134421b90db08aa320a1dcc0bf010e0ee21ffc3b90d661aec2cc84e2877339242b98ef083df1acc35d84dd021e02f4059800103de0d541ff8761077212d470e4761800216346f18e85078209ec1f08ef528be10dc64143ff80020ec41f2c61f0c2211521dcc0bd0166021c000858b0b1a0ee46e78e3b1c8e0f0413d84cf21b6320c1db8d18877300042ba84b51e010d5608780bf1dd6000425a8eec83df16342c783e482670ffcac7410f9b5202c40c9819d1b564d446d340b5816206ba043c0bb016a) (q (ReplayFast.packedGroup 6 0x216a121c0110485055e0088156917b004492e48bb8022495245bc011241100ae008802a80f3004403c48b193ea15244df48ab812610aa44cc70313c12226008840b245521fe934819b0312406a152c72705490da609e836890d304dc59646bf8d7e25e222dc03308b50f262ab83c88dab1c9c36a43158da60c522dbc61b0b6d215e31b96808f5318dc3d4483f8c6e5d3a417c0e323f50f461f483d080cb1cec03247fb81c64e023f8c0e327690bd607182f485f7038c17d42f781c60bda364c0e30d911f9e07193748fa7192c42b47d18c8a55e23e2c6f924811f0e11d971a8f8318cca894793a16e42623c5c6cd29c51e1e1bd96c68efb56cc000477b8022103c11092d68eeb1dd485d81a11efd1dd60c6818b1f451dc63a987c905724a4c2fe83408cef06a415f45eda0b6063c7da44b382fa3d5a256c5190a4e27d2255c05f009e012c03186a90d5e40c21bfc3ff1386283c02f804900c6292c1bf8a530a06149ca1484ad0cee12ac7d8437f87fe270c50785ed147e11bc256837f0a4a26821bfc37f084612cc32787708bdb0ffc1bf86430bda268421184b30ee3111c28981652ab917b61ff89c30bda283a33bc04f0092012c4d7904c8be706240cd90128bdb11ac29284ac89bf1aa435784de895b012402584ac8a2f3c548658433217d12ce1bf801d00c6108c3279450895b41447d584ab80be017402781af13ad0ffe29f8b1c87b314ec58e43c18c9252421bfc0b506fd0e8e02f805d035d0dfe50789fd0a5e270a17cc0e305f10da6a2e81ae81eb00bc07a43639e463cdc3778f3286bf04ec4ed4345a93e52cc227826d0b4a594219dc0bb2bed0cde1f883f9233d0c7e31686d109d625a2189c8170f7e1b4c18f967d06261714930430984560e8c986838b18810b2e1158fba857f53a419494a484df0adc18f940e84a3094485d838b215109461c8968e83df038c16582fa837b50a458e84e71859043e239846d1829037e134826f037a077a040c01123e64e82035c01100964b52034c52126b22dfa033c32922d5019632186650d25010e1db91a4807b0adc3c0402d876e14ac016403b86f60a7c8e596d88073196433b40378cb24962016c71125e6475a008c02d00d600dc00880df0d9a00e401d890d0456476c449889111164bec40b91c90086244c01e89350cb21744621955711ca1bca021c5830df6540c48b403d807a245c2a3853b1246145c117403b807200b401b801100d6037c11e879311c6476c0e48893105e4bec48987c1283e24c42e8858d0cd624d490189230a8e245a01cc0df064a037c016806b00224c8444888170df61b3401b85830076164c38493690dea5bdc01c886d056a010c1ec86c911fa23c481288f70a8e23b2021c06700d20ce201cc067007200f403484ad09560ce47ec403ba3b60c7c15b8e62805b004403580df006e476c44b87571122205c3df863d0d9a00b4032803b064a0decb3c917f0f0e49bc1ca83fb0256083414e85df057e1f4c021805a807700ec01e892d126a19042d593450b8a0ffc379406580d2019c19c801100d6037c01b91db1116472412287090e4e01943378659053e5b643a182b30e564434486879307fd00de03580df002200ec01e803701025bfc4d488cb0b8a16ac32588bb116214ac1bd8ea0810300dc00880df007600f44688081021e232c2d585c50bc62334ad188b0821f01ac31a8583006e004406f86cd0df622c41628325116e1e4c45582b71cc64a4a040c03711a2004403580df0df61904322810f117614ac8e893bb0612224c44888c10b8a17243df88cd27fe22c43c581e5058a19844908080806f004403580df0e121c9c033803d00d24c243a181ef006e194c326898d021e0edc19c8935064a455a01bd30903de0044393806b0e121d0c11980df0d9a1bec01b803b04da0a64128810f2642225c3ab8787126909460338039007600f403485ab279a171419d890106523f7c3798ead22ae439416b83c083df08cc008806b01be1b3401b803b007a196431781ef04da0a64a4c93971126209c33b85c50ba216ac1bd892c83df004403580df0ca61934b7f801100d6261c8e8888b23925b64496410f8efa232a06fc0110aa626ea035c0df04a21dec03580df04a20d7c1a2806900ce0cec0f78329021e0d8c46583691176037c4688251066e23143c5852f06fe1d0458e436986520044366931b29c5043e128806b01be0d7c1a28369021e22da1b4cc5900210d160f78011006e00ec47d88ab11d608cc984865304da0d8c4808299068a239a1afc25101be0044b5a835f06d222dca2388b084a3037c0358011006e00ec01e8a41132e235c11993092a8e194c1368a330532094448293cd06b628744b6834586ee5352128c2510021037e06f8a410ee2037c1a2879312090d1600880df04a301ac4cb8a410e4e019c01c803d00d20b4c194833b068a3f7c8ab84b31d5a09421a2c74524461d0a128c32900221b3437d803b097612e48e7887b10d60b5c87140df80d617b406f806900ce0d14169833b039200e401d803d06521f1206fc345039200444c880df0f860cdc4f683772d3a0cfc91182510a5e26ea1a2c345132241b448143378c9e00dc01e8336868b00440338065007200dc36683452d6a23ac47183ff06f6538c4808179244606ba1a2c011068a23ac1af894b288e244a1a2c34520da) (ReplayFast.packedGroup 6 0x19cc8d04d8f889e193c9a4845308420f0a6c1cd83226535fe6bf81729b0743dc2da91289aff05c4052836e9afb183ca7c425d84ba1102520c20121f127de52089f694233ebc845818f20a517b62f6908c92f3354c4b0817b142225e4339905c9aeb35d4834901b032242ea6bbcf191e6e19cc7974d759aea42240c290069aeb05fc9c14d6b9ad63f4a6b6d48702e135ae7fb86731fe1357e8de91310ce647025e0d065178205f40bd8f50977f521c5694ae7a2623f4c25d912695a72b4c5738f6b0306401a573c17d02f63d6a4bccae720e112ce5df89790966419a6a9d1ff21352636337874a8c43062c0c38f5881e726343bb409181220a4411d88ec81230a44048862101e5022604480a69a9f023c28a4d3f8c22187c22646bd8716425207bc6bd0d7603da69dc8e305ed34a6337837512cd348e20396fc9a2301dc6884d1b80e201b427f4d19881e17c4688c07309fd33d6b6684f8977f25e48024263977e1e4c1c7914884af098c12b4cdd844225b260dcc1b21590bbe177826c993752f466e94bd08da326a669c61527b9002e78b90cd21ae002c8624bc78c1e2f1a652c5d10b9a32921f1c40107c5116e16c845a99a30c745d94ccd8ca6114a64fc65919e90baeaf682eb02b132763368290976b0a7c531832514a9099e5ee846f176909661338258935f26bc11c4c1b983644e256fd09715be0e441c7914498bf06340c58f9e954718bc3198aa298bb18bca979498988b591ca168d7e9887011c02280411f0122ee01088ba8017406421a800a98834d54207821c983f00c401a802f1e112d76aa9948f16b91eee0d487ba98370e348b64c15830a060c7cf4c0f8cde1294237946c95172a2c1c783912295002e268800a97e319bc2c685e918350b460119766838307041684bdba02a365c49f4bc9a56a08e22edcf7d2032066c85c433787d60cda2e7c5d30bb6173c6be48bb804a056207bc0f711752f067b28183200116be0c58f44843b17c42f4821d0b5d17ce7a985f3207d2e7e233915896c34b3c336935e931b2d844c64b7583023ff25b0c3912e8925a64b481e116bb16443604b4582a200aa166c04d042601e214bc21904b6076c1b782cd047619b41a68296960f03243464aeba1363e140c1902695cf426c0bd9026812302440ac487f90fe3e8c85d818320892b8e092812722c902ce05f80b31f5d29063378a410f771eec11c496d809225b2556caad1eed2b7e883838d22352b4e8348f7f031e406a501c9a914052ab62f990b49517442c1c6911e94eb3ebc0c1905294973cf4523c18b030e3ce24c6c9a913191eee2e687ba948326bc2e894bc947f3db40ce9008946706ac0d68078943b443484d838d2241188e8388193204d184e309862308a52866550846d1561285681a907f031e3e52508d08b219e05ec8294a039e763f0c0c18fb893fb17c4502807893e3013c1fe807893db0dac3a549e18dce47da4efc5d10b8e2b9a4ebd05d03063eda048c09105212746a948cd6937730fc1b98bd4936b083c58349af867e11cc2378c7687730ca41dc9292935306043bbc9a9032e1dda4d4cf5d033a3fe24cbc99713523cd42188f2c935310cc21a91a693433e14838818f204d265e8d08f2f086e46f2443c46308ba3ea2123c325048d1d66115930b0eb21f0201dc32500751696313861d2c8909f62678121008e00bc05f94a92c4e221c3f485cd07ad09560dd827d009a10242d2921104aa22f4af243a58df20e924c8c0e3279126367af905f03063fea4c3c1c9265a4c1ca1e47f58b0607243fa4979820e419c0bd81831ed125ce85e84371e2525b60658078865b196c1964969837e078241cd40f1072475a4b3c10f284a3112087c10f180a11bc5ff4961a0e2422c339908e92bb067c80349578c2e183cae149518a7a14e466644038a7e55b21e4d2eb08060f2469f494b962e0adc5c24949850e4cdc31449438d9a5b0249fc943127e2b8a4a1c94312925b3456949498a7a2ab2428c8510fad251ea52943a928b414ca2490ce92874a6c4a148518ea651ea213c42710a1250e5458a75058a2b7a49fc5531559207eb16881e893b0de415b86fd093a043443587bd285524ee8e793bd28750c2615c83088cf718c4239867a9273126c20a83b7287a24d441d855f0ff210e249ac3b725f250f2498c7210e461ac4a22442f8cb208ac14f83770e560d6ca41885d085d24b615c8956924701d49cd45a7a422169c8fb42938526289a3c0c2b90f01169e2f185a6874f0e9c1e1491b809a06ec476463f84320bd21adc22b0cb20a7c31f96f484e3183c39841d986b65aa411b82c7281619340ec8270922f072460f8cd326260e3c66787b0877b0364ab183bd0925244e6618578921b0404aef48c9805e00d428f84150c624e1c3f248b581d25bba454c033006222a446488b50572344401980350b391f9624d87e483d70b7c98e8252802300440f54909802234a2482c01116b913c600884f090a3004442841d78022075a481c01116e92406008902c91fb00445a2423f802208fa47dc01129d50f6e00883da91ef0044b8848f1802247ca476c0112d7923ae00892e091cf004496948e5802259fa471c0112c95235e00892c690fb004443e48d580224f1a468c01123d92336008925e8943004425048cb8022496a462c01126710eb600883ac9183004496b485b8022)))) (q (q (ReplayFast.packedGroup 6 0xa5c2d78c0f29260a9c1b08aa304ce4c5c5d742a781223954153836f081e096c2d589f6917b5a2c45ac98d01221c8472a934d0eee54aa403c66f0f7717acaf392530a0516be2d78a1d08de31ea210c42120dd170e14082790b851dde585855b0aba433a390c66f19d6024213bc277050218a2311ca031ef50a9e153836e8c27065c7b945af88e628720c8c19f03423d6a0c7c18f0b5e06440ca8f5a8b5f3dac0cd9006831f3e8c822818f211116863f483d488b725443bb81870b5d070673d8a471e0102460e080911cf6162c2c6866f1e0235940fe85271889103622d94ba8383070409a840d01224f64b368d5f1aa6157458e440d838204d4ada41c1a7b210342d081c10122579cb36813b0282184c0b889c725c62d8c0aa9351071221fa206ca67012225e4af3840c8b43070453380910cde4d24403809112f2058c6b59349165e357c25d872083834f6433780910382103c53395e72cda201c039813b0be21b9c2d0861382ca2efa2d0d4b30c2605c42d093511b51070653380910382579c048844f080e140c09d8171081b4d444eb41c182ca25e2079c623089d024604886bb0b161acc33789ed0d5a1ae43a5836d12d22384af394b500020ec42c685e912ca03cc0b28bdb0f76344a079d5e7296a00041d8866f01e6102c24a8503013e04d409d80f681e71634337858b0bd22fc43dd840c812319bc0798705093e27b43a486e523ba28acaf3861b01d6023c45e814f02aa22640e0809081e74f64337874901e61b9433793cf0e9103ce33787490dca1c0c4f6872f117a1d2c47088b506ca1c6cb1e817114ea521c0794a758dca1c0c09a954c94cf19bc5b94a4792124b8a0ebc36703ad26a6ba38f7092a3050c4d446318a7e2542217c631085d255637286d4919704c459644f1945613c21a7c34f11951a7e361869e90fb4af44aa464d8c9a21f21a2c64d068903d605d80f4847f1c1411f48e58c4e239250ecce308da328a0becfb521b205f48464a11a086064c8434a09a12640740c18f829407061c0c58f5692e743640c3905a92c354ac29f89a691bb0db406344ad895a282429089dc81af035c249425184a22872200c40107bd22f638c874a8e4346a46c991268d3b40cc0ce8f928c97023c2894623a692101c6c78b2e8b9f2a541628a7e866f329419b4517ae0e145c2a385431991145e66b854d1a0d00e6923924b00710aa6154851689673c7c21a8437229d0aa63258972854f0aa41538078890b10c421a8f111e3a0e3479443e38c5a18cc49f4337996232a214accf5052a13e409d825f052a059c6cb8cf5066e19bca5c829502b604ec27f84072cbe34449d383e32be25b2c94d95df240e1ad42888997110e17b423bcc6d0a4231e219bccf5052a04ec27c825f052a059c19b8dab05290cde27c8295027633d419b816704bd0cde27c8cf5052a04ec12f8295027613fc2038cf50cde4e9c68c965f09f20f8c0ad81692be209c419b844b8a22144c35a92a684e31c8439186a904e10cde4b08557274e0cdc94d934b0512357c4cb8307090a11dc22544858326417223bc6730a42360c64843379abe35dc4b0807f066d112e0c990528893115431381c31179111650891aa85e7058c99d4295a6de0a5214bc47721150a5614b844905e633d42428445052a15f2222c485052e112433794bf1b390a56222844b269609dc14a448599ea11241798c4c88b7062c0c38f5a889312142058cf5052e0bcc22d866f290e123c22484b2890b33d414b82f3274e19bc2be94bf0d3a25e40b28484896712cc0b29747297512ce2598a0309762f02179c2970cde0bcc05285cf1a225b2a179c2f311ba33d414b80cf274e19bc179919b296a15c40ae94871b5e188c3398fb7033a4172179c66f19ea0a5c067816b296a05742e796690ae24e9c1f194b91a2230c494d95df240e221c35a851105e617b498c8b3f1646148c59a4887910e299a2e7c297019e04fca5a857119ea4e9c3378d19052e521c67a8d6b1abe36bc25d84ff080e46a43399126890b582499d445ba3c6034c2be4297852e04d453a8ae6852f12146d2866f19ea4e9c5738d1909f2344468d857d05664a6c9a5827704f2194c903827f052a1aa422196ab2c6619bc159824504be501c9d3817102f24cf414b86212976369c2e781a708b612ec52344859b4a33d457384f902e215f42429351280e28fcba28391297536965738d97827e14046cb46218c425aba573cda515ce33d4626c66f09f215f42058c4c93bf277c49f4da58cde36942058d1b091d36c61198c9c9b4b4dbc67a93a70cde346467a8ae71b4a346c9a889789b4b4dbc67a93a70cde346467a89d715cf33d4272866f027e140468884ff2a9e101c57396cb25364d2c13f95df26de36bc4cb888718f231dc5ff967317292b9e67a85010cde4e9c68c813f09fe101c6af8d6b1b4a2b9c25d86732351116e8b490f31fea4404092845a9b5f414c0ce8fae9b5b18bc9269498947f28fc0c38f489b4b3fc48de84bb234128462338faa88ef065c7d74337942235dc6d2843501321dbc3f18337110e11da6d5c13b14eb13fcb2f8a7495d7102c227464b886a10c478845a1889e192c2d084472c7929d6203844e93af354c4eb8aeb0ce629d26d4c34d10fd369e7d281832095369605f80c501723c1253aca75219d367606880a50565365eb44844e9b27) (q (ReplayFast.packedGroup 6 0x32cc02287ff0fc21d7c6da83231c8e0e7c22e95f50a8631b203dc1b705ca103c44a821703f601cc2c6858b0bd23d04176866f0cba155c2ec83e90d76372400086b309fe138c66f84bb1a1605b400889d700f60824000803508fa1ffc3fe875f0ed204a4afc8db68cbb0b9472680870cba15f43d68323030e38723d6c0011dda0fc42ab8ee7073e11743d6866f0e7e11ec13a87ff0fc21544afa47ad9dda117477e8001076234fc27285570b16163462287ad066e0edc6748d8919c91eb6000839f0b160cfc1e985c919cd19762c5858d1e82103c74382ed07223a92172c0010d7227dc39f82e50af2120c347963b0f5a187c35d850f04ea00042c5858d096a3a141c783910a2e4b146d785210cba10820c1ce1f0306379a659c43108f91eb625a8e4a8b3310c477542e58d7227dc39f82750cde000401a83b10c3e1aec7268ef5010e0fcc0958579010a1a3c2878efd0b3258ec74392c51dce55d41c7820d0e1e011c762875d11160b943d691c9196649b42ef4a258b161634622877d0a5614846474a178002136625a8ef6815b16342c585e91dfa3bd435986bb09b23b9c26580ac93ef15ac35c49998002374477a46b98002373c78042e7860236ec027804b0b1616344e78a17144a0d641734009800200d47288f031cf227dc04386b907ea1e2400448d781b2102c46b47e78b921f9a2d7c301009e012c000858b139616bc4cc85ca9baf10c47784dd5800212ec6fd4dd382ce374625c8e049b9f12d477d4dcb9b9600021f4c00107d20fc47714b5d82da0f9235cc123025237da172c00107621acc35d86b90b161ab410d82e516b93736031805d0919372e25a84bb1c0537260438e49018a38ea4e5c0010b1625f41db89ca9b8f3bb42b18e4c9b833934719817b1c391256031805d092936fe32195249b7b16d44e649ff847227fc2e48a009b77018c03088949b6b36d471e811f1c1536d608e81291c1d173e2e78af49483108c520459f8c8219142cf95810d31176e55686730bb51a16383823d0d0a18a2425c84b09dd0f4e1f583d3273e11ea57dcafb0e39024604882949b6748341ef4daf8d9a542437a479787e21e5c23e4daba2d63fdc16c90f49b53579c2b24da78c2e4c0a520ca031d4650022aec20f1481156e2ae855b2145365e162848099a3334468c44459b4e1112668c7210a8e0d4a390cd970e423342580cb0116ad369e22e84631f4d298e52b8a63058a29526cec37b0db24b74a914bc7a77e2f1a252cd9d0949369627c90d4978f08dc3288bc719a618a25a4caff064a2d226cec557181e500a6cbc7211679035e20280d681bf194c06f4d93992611ac66a4d91863a0ca45e14d83839218e4129493b828624ea6bbc6cd06520ae41bb8ad5294532ae1b9831d1955331e6bb8c6b08e6331a6bbc46f28852c0658b82c5160135ae26584d12075357e19990e48fc71f8c23e4d199a322c041928b5688a7120c32284529a330ca468c4d538556199ca8a4d5197720b146834d1996ae0c745e84d178c861d0438e4d13a9ea19e404a841129d931166228d909a230b145cb48ab86e622aa67ac37b170933be36686d7185922ae15e88ab2ce533ae8be84cd2071338eb6d8cee915747a447484c90f7a0c521e6c3a911550c4e15b831287970f2c1e64cb183ca5032652c6df057a21b264fc66705565b42648c4232b9131ee30a861b0d2131364a592c098631af4831819f1ff11a1e343827697e3038c77f4bdb89da5042491c92329ad2f062928baf89ce2eba5dfc07500da124a5d7c4ed190d179e27684e716910b463fd82d11a7517962f385e500f12dce20296fc965f185430d86949333149c29289988e47190c39142a98c8a0aa2585d349145d09ce13980232c15252e30b861d0d291af60c98199201d16a685586bd21390d461a885a88807100c68b854f19c50a9e153894a86a30d4425a84b71fc52bae0128104899f46fc82d84cf23692b9e211848a877b0ef42454ad780e25982569c38516d1034e29390228113034c044495184762542551c617052129d67808efb0ace39422acc55914e91e0637f878094cf0dd45c94a4794ce2a8a2b2c56515ad28765238a1c8e1b18f43864a238476288a551d1890ac242c253aca750ac2158c8dc4a75a1a2157c8654a3b80ea4f422b2ca3b21aa159486745598ab215742ad90c894cf15642ae90ae948f15642ae90d4943b43642b091be9407185430d869693ef00041d88e691cf2354483a95cc93db2f541628c3e93cf0cfc63182c517ed1e4e17e931123ed098e3c98263214d275e0008437086237024e3c5190a4a32522c0c6190c221604348498d80020ec405283e48cef0dd433b49858d9a0ddc15c94c9239d25e6827905d0b6a4072412c0b1104a4872146c40f08161a520f9c28d0cce07dc0f9935e92d3103c205869892a307cc14848bd880e2baa45ac00107ea0fa477447bb86ea1dc43eb86c48e430c941948afc8b87279c6d045af93fe0edc4c242eb85d62b4a157c2ad055e01e22d5c5330a7a3352210cc91076e3502154d4b30d290a9e15e82b91601099e15483368123099c048866f06da1eea14bc42108a5099e337874b0e4222f445a849f0122395454491dd254a185430d8d232522103402584d709aa109c443826702ca265c3bb8c6e84cf024472a840d09aa135c3ba85c3193e221c09a804b0532) (ReplayFast.packedGroup 6 0x7e669985451ab907062a88cc0836f3de40c581871ea9060e192833e82db188451f85db0ce6317a03dc07b1862061c7ff40ff8aa6332207bc6cd169d03760c68c30815b02b40cc818d03423d72056c0ad0c26418a056c18103163d8a04fcd911691021e28c8938801315bc00440858e0a193203dc1810d7900d62218b7280230fac13e400d8dbe1272004c40b10f9001e3618c4080030034031805f0012140c00680070c221ab410480010e4a05a46e54001801a0824004800700020ec42d784ad07ca0574954400d800e00041d8861f0c221ab4004800d006a00443928d6302d2115404280868023001c008813f001256d4484800d001200041d88d3f25c500d60038011027e0024b364011801a372c484800d0012001c00083b101fd0036004800d0022001c09f86190c22140c596828c80233f9477e81fd000e04fc00083b10b16140c2058d3f1dda085c3be847308d6339a006c007133205a47624009800e000430c861100f600240088009000e000425a8dcb02d23b02004c0350aae001c0008ef507e6002400386110d5a26640b487250ad63c02004c0090cde3bb404f8dc5086602fc23e87fd0ed2003204fc0011dea374c003407b800e00041d88d3f0aea15c435c40118ae615c400886911bae0c6a01ac0070ae63c02008c58d0b1617a400385730ae2103c2c0400d897257e4702807f02b638ca004c0070aea3c02003c0010762162c2c68591000e0024030804d009e36ec0068e4d21b6393c5008a131ae207749df8a290a5226344c5400d801236ec02f806100c6001c00083b10b1618442c68591002227fc0068567006a2634b2c85031b76013c02680010b161634730945f0b2e284a01ac00d00121634003858b002227fc29280ac801b00240038209001a131c27d4011801236ec0258049030500366dd804f116a012c006804d007e000401a8e1d1cee3b9c77e811d04060e7c2da85a10ea1002600380010762002403d8d3f081656a403d80010762027c0048d3f08160f9400880070a0604d407b81651ba9021e25d8e0680f70044003807b010b021458e407b8022002400395e727c63964727807b2c063bba03dc5691639004672680870012001c27c95e727c6131c58e801100f2102c6e340118002396477e83f5006a16342c881190276050409a8e051d4a387406e820f0f320c140fc8e768013001c00083b10c221ab40048b1d00f60f9400885270a32372cab392a9036e05b439241b78b1616346ac82650b92351a008c001076201ec1f28ef509723814ab3809f0022370203dc00700122c7403d80858a4a00042c5858d0a32021448483d2810b24244e3407b800e2c7472685611de90026004800109b23bf2004c00700020ec40048d3f010a29d458e4009800e002404281c08013001cabe8b1c800f1acc35d800700f606dc000858b0d5a082413a8483001214ac1db8d17143d09d61048dbb009e013400086b30c320b9c50b8747096a517c1494209860236ec027804d0096163477e8e771dce172c6de407b800e1acc35d807b036f25944fd40ad8b1616344ca898b0b92262203dc001076234fc027804b0602272c2e581b70013013c6dd8301139601342c68995131613a4a2f400780020ec42c586110b1a1ab400487251cf6345c2f4807b0ade001c50b8dcb015a2d7410b40ad9b96000425a843702da370a003c6b30d7618444cc80ad000e1374a48922080f700243568d170c221c949df807b041209d400083b11a7e085c21889d7097605b470042758b1a162c2f48001076234fc77784e50b1a163c2008001086216342c585e91dd2117463b8c7518e6318454b420980020ec469f858d0b161ab468b85e90c221c947768efd042e10cc6e288dd1bca118c3be858b0b1a339467485cd19cd01ee00080090b1a162c3568d170bd21844392807b09b200041d88d3f042e06de25a859880f700041d88d3f0b1a162c2f48eed1dfa266410b843302da3712004c27500f60b9410481b70ade184430c869311ae102c157813b065e39b400441b78c3e18442c6858f036e36cc0db856f0d6600041d886bb0976382409d965f09c6027c00841b78ade187c35d850f036d0c6e10b8d6484eb01ec2c6858b0bd20b942b78f4116e10826172807b0ade3c0203dc2e50b1a163c200807b0cba00041d88d3f0b1616341048e4f1c92391c218845d18e631c42e48c76842f16342c58337194e0d6465742098c3e186435d850f0afa01ec32e8001076234fc17286b30b1618442c685910412289439f869504ea085c4eb843101a2514c72f8597064613dc27a84e3059a0c6c7398e2f0a123502191c52b2589085e308861900f6187c35d850f0cba00041d88d3f0412289434a857d0e7e0b9425d82171c0204ec19182750002162c2c68517258a14841e9c4210b92323a10bc001076234fc32e807b0412184430c861f0d76143c51286950afa1cfc04382e50aae085c27b832389ea0aba10bc66f0b16164410b8c53188e514c0d9421784ea187c35d850f00020ec42c582171cba331464742178c3e1aec2878001073e1e5c28b845d0b920f4a104c61f0d76143c00083b11a7e3bbc774843108ba11da0dbca251ac901ee32e8001076234fc1728557006a186430f86bb0b1618442c68f410bd2103c34b8dc90cde1cfc176889504ea07ec10b850f00f6392471c83f10862))) (q (ReplayFast.packedGroup 6 0x3c64a4482410d1a033c78c813129ae44ac5838f850ee61da417342f388c63e12171c4d305c509061798241225e0ef481383e72b9e41c21f3c3bd204e090489783e709aa44a42638571225644c42ab81971f0a5bcca438f1887cf0ef481383ab20e254dc00f81972c0a3e121eecb430aa22d6a120c24107ba3f4a1dec2f3077a57ac0ce8f8487bb0f74487902687bb023484d815b077b064c83842f3a13602360468187204d02360d1808d030241c4076936d05e644bc1208fd285cf588c8984281a25e090625b9130811b06348908241026a062c0c08f8520e203b4a17845709a6521c89484c703163e140c09071011a068c78c933b03520d340ac850f22624cdcb79912a84835d340c090708407080c7c6845d1f1d080e2318b9e816713348ad409b8ac615848ae408186c249fc04086530022029411b884d03a6026c05980a506c205e46ca92b0816705e414b80751659026e1b094c724fe08dc42681d3014a0eec0ad81052ba25bbc03a844f2ac21a3c014ca1d163900460408021046e0d84a6383bb0ca60a041738241109a06ec0e9802911aa0294008974124420414ae896ef089e120c835807501360f749f5952681370e1c26d81c080230d8411b884d01020904a63802124fe4a940dd80290432235405281ab02b628cc478844f29160e1c1b08d95035a06ac1b08237109a49fc10c80a5089e27c445e83e7085a0eec122959b02220044b2e84df0381004662185570e860044059910121fe12dc7e74011813600447e040b38402080c8b5401181363fb47fb8f431fe63fc4785845f0021026e571809b1e6a12dc799409b8166026a140c361010249fc1408240810302041ddc2cf029a4d9a040c36111ca49fc3298707010209dc4294081814a0d8411b94810102239493f86530e0e05440158d9504ee0eec9ae84510d620ef2040c36111ca48ec11b884d24fe08640528081035635f40ba83bb0ad11e5e5bd8b0e8d4f1a9c6df46df8c861cec38f458f8dbe163a3bec4d10996415a3a3c2c5067d14a6086852881e303c491744658e8e1b341bb877d06520ae456a84650f621f5456795110726194c052823317991df65ac83770d9a0e145aa8a5d014a2cd433093970c6a2d4491b8b1d09060aac1a2474786ee193c3a39671014a0db462c8b510efa36545aa477da8465334234949e8e8f316452e440b881633c2360c04b264d03d621780f48d7b18cc14f86198f4a209c30c46bb853e1aec552866d0d821af494846c1853e19fc360854515351af6552866f0d7a1b0614f86c1150229ac1628aa08d830a7c35d8d0315491af61528aa08d770a7c2a98a968d730ae41bb8659063a1e1c40f8d9d0faa4a7a359cc0b131e240c64946ad86522ed234bc643292103d632c863304560d6c14f88550f820e4c33c8397040e0fe409480f48d0f154433fc4b10d3e322a258c4b119121ab434b8c008963321c33f84b118024a4c448888b112e1efc248875712322e5a33fc67f0c6a18bc31e8c81190a539454c467f990e19fc3598c848cff19fc54c84b1180208ac31e9697172d19fe5928c870d3e322c343873f096230045cb95390b8a23a443d967c8963321c34f8c8b070e1a7c64586870962321439f8b97064a0de433f914d06ba0cca258cc8709621ace59294991122205c34f8c8b06524de46418b9706270de418944b198d625f447d854918f90e16366967685bb0e1436c86f9056e0c7435992930e1e17d42fb9245113e1ed443684b105b91ace1c286d91122225c3df87572856061c8f0468798fe1a1c29f8c8a8d0f1a1c60086ad9a22321a343d3f318fe1a1c6448b25172e0c74428936a8d3f154c6354687964a321c3438c8b0d2e3444600469786ca0e1c33f468798fe25f43438c01120614c463e4687990e2ebc4c2467f8d0e321c34b8c8522e61cfc63f81a92156546c33f46978e4e0a548b79173020250a2343c379172d1a1619991348cff44d41928b968cc706a4706465d8cc6178cb3d45c98b924c32326cd9308e611bc63646298572445ca4c461f801a30aa0c1c18316d118663e081c50d3d184e1d88d688c23476c14f92768bb715242a58cfc841342a40c3903481bb037410445d9a07a061c85945cb86e62e2a06ec54b0aa2341203dc0dd00f50706b1b81c10a9658da2d7cbd31ab20b1461e45a181c65aca2ccc2770d2d165e32382ee8b2319042f286908b1f4ff4a1a438387065b7a2c6c37719e9162e1ae87fa8b03301c4324569829a2d12294c6d327c9145e0a382b90e2601a4445860b24e513ee1b08aa489bb0adc3fa44d9981a13a460044ada5f60a3a24ec1c5107d11f66b58cea81ff154407f41c18aa6070223bd6550819110e14583f288675954a17840c80030004342443180021a1a210c00117e110060008a2284ef000413b43f5800257ca12bc00104ad0966000825887e700044a44255800209521f8c00110e50fa6000889887cb000494343d3800259321cfc001289d0d660009204869f00047d9432f8002480a191c00117b10c6e00087f085c3000417042e380020b8a182c0010cfd03c600080f0860300041a740e9800203a2177c00124150b9e000920e85cb0004314429380021b02146c6412d4109f608b8115003e01b40574275833e402a132c6672aa9085e400962483f34b140fc42099aae151469641fd8c8e08cc15582ef0365) (q (ReplayFast.packedGroup 6 0xddc936801b00c2076c39380b500321a2447f8a27119e48fcb4f95ba816f042c05a80b702b250dc83694910d0612520acc01706ee042c0a1815903ce29dc46341e78a7e005a0acca43288e250205bc367021602d402f80490096535c4d44009809e012c00484db016d042e05a8049009602dc3608571021315bc20640b7816e005a05ec0171306225434f40ab802e131c05b40a9a8762154457404d938a14844ea403fadc6148468c400980ba04240044017807e040400b837e8033013c02686890b81005e05e803f02020e8c39f80b500be0174024804b01562c740d78017113206da00bc05f00ba1cfc0d78019002e28ac05440ab80be102a054c15910f900fe01f80a9017a042c055805f0032005c025806104820acc19881e70f3225044b7890713ea0c749a6815913aa051c0868ffc83cf042c0f3893712c64d344e788ab067d079e055810b04820acc1b780b508d2018402f83310d46079c02680491b61079e502804b053207a40f389cd11fe0c74086903485670d9c02e806105660b9c51b85f111b10b9e02e806105660b9c49b8963127a234a173c04d009218bc046829f193a22e445982272d2d0906024804b279507a649b893303cf195c6d6410b869202d4241801d00c6042c0f3857102be056c1df835083cf017c219410ba87e0d2405a848301560124025845b0ae2112c3818017003a10ac19181e7021622c20f3c9ef0a9226f2085c10b138a22d4258410b82160ce4488410b9156133c48a8523124d02ae05580b500ba018c24792bd1c321aa4903410980be018c3be40ab9756506c5028703016a005c00e806100c6120c3328643109610ac17285ef08622daa054c0a900920b9a054c03f016a15c436089d9009e012c05484cb099a413a054c049048200fc05a804b0ae222f201fc37f05d62814024824100be0174027804d007e012c58e839f137e229c51480a9015606bc4a081a91412406c86381e903ce042408583ca873f02d402e8063092619943e0848c85d7012405a805f00ba012c0308063073e28ac372849326020e1c0d782ea873f28141cf8a01009e012c4e489ad079e413c086892a873f149c1cf44cf809e012c26743a3816a01740318492873f012405a805f0096535c516437f941e14f44e140b5873e0dfc1d1839f11860e8c2688049009e02d4443897a816b0e8c26880b5003a018c1df8997016e15f40ae80ea9187013c02488c289a30e8c1cf8049009e1344461c887138517c614f808c89a31344b4580b689a3013c1d180490a96221c4d5439f89a20e8c1cf85f0917f4d3414a45f1940a26c403080630be2013c0268049009609040ce8978873f013c0248886817b0e1c05e8957073d22d6291895311864b6448f44d1874601240278887116a26fc120804b09a222fc1a489c3016a067444a88d58a56416a45fc05f00c613fc2bb44d1809e012444389bd00be013c02580630a0650a426d9059236613444d248b5809e0124443824100be012c03189bd116a140ca1488bd833a416245ac05f00c615dc68b877d92d613fa19cc05f00960184192810d067240d2222c5c50cce1a421ecc60f154500de395885d006d0e8e22296cd088a0f64024804b0efa26fc4d683a308b622d44a781551356147431148b58096012422d89ad0032005c19e8159145614e44d2477d888a152429e89dd1456153c4e4444587b2111452985530ef911161ec877d009e012445a8527088922d658e83d90efa154c08048958d82451cb45894d132a511c48a477d938626fc3be89ad112a26ac05b804900961b04b45857312f614ac31148959386141405a477d938622d42ab805f00c6140c36043d9912a0f643be873b06fd1df6027805f00ba012c0308063117a270c4d689b9140a27f44d889bd0b9a56f426d89a509d61df48d848bd8e922c7402f805d00c2018c4fe85350a5e22fc46a88bd13a628ac4f748d5939e28ac4f548bd88de173445e48bf940a273451589e2917b013c02491ad08ce3eb21ecc89507b226b402f804f0096018c28184db116b14dc4d24899a852139c4e9489580be018c3a0873d112a15cc27f896b278204042a9805d00c20acc024804b137222fc14f8a3e912b013c02584db016e270c2a789d890fb0124025845a90e7198438648658cb6542a428c17527ee05e2426cf750316061c7a847ff8aa62bb23fec73d274d1fd685d818121111fc6b9f818716e91f86192831d09ad1f4e1b98ea88f831cc435492bc8f5b038c471829288fb057c23e47998cda5b345b187310d6a0ccc28896e309fa45040af82088ee71994197475d962a153c58945f38aa62c4a2b4c90f02ed135e914923516ae135c5b1927481bf4f14b5b8405014a5284ab087d301bd158e299823889bf152c08044d789ae08e4913810089af14f459e44d38cb218cc14f822b0e560d6c42e8d1288bf41cc0c9902888af0df41ba8c1088a32ab460a85f287cf20dc85440f181e2135c9b740f58cb20ddc07a9258877b03b49e942e381ca044cb3282e284833e6c0258f5b05ce057c12042e780961032140c66f2d9509060c98f6a825b0fdc096875c811b0ef4120808d21360a0417389a1019204dc0d742819fa6023484d82e7077a26840648241296a0a021ded131011a426c0ad8fd3048212dc9ec912e85e75d3499d42e782620904583868d29ae44ac1798f85019e) (ReplayFast.packedGroup 6 0x25e37e849b10ae147c9a1841500ae02fc23983f723aa20cc93d879b107620349328459076e03ec03f846d1192160c279880f10221fa43b4809707721e0c15d824907ae0e844e0874c84934754419862d04910ee68ea84f3102a20cc316930f0dc2092632b963504924032007c3612d49000e00780032e560f2465f85210c6a0ee465e8713065222444bb88170d425b021dcd72b197e148431a83b909720fb21dcc3b919790f262ab8cb90c8604041e492ab154a0c24608400f800614cc651400389365cac2c186fd082a0edc28f863710ae47549a18057106620ec1fb855f24f620343cd926508b201fc07d8461141a003c40985450005118628f849b2686105402b846909ca08a60808576801f02fc01787ed0eda11ec04b846108ba498c1d08229001d116624d851f076e499409384bc87bb04043218690879b08ac15c83b7051e261c41c88330716333a1ddc49b04560ae468683470f9a1f3c97d882123ae12ec285436d81422b3213bc54b07b908d60589731272908be117823508f209da17ed4290ded08d621681d70e7608d44b382770a7a30745c0952d03521494276888285df1cec152422f846a0bbc117823504720bbe17792f50a7a224440b952d17010bbe29e8c1c8517120461c4009893e2a240044277963a08d6393810103af08d40eb8aef04ee075c263828b175613e458e84eb0a4a46fa145c27703ae4e9c60c80a1269250dc2a28a87186a2c5c68c82a70b9109de13b81d7046a31945d58545187509de0eb8c1d171e131c216823908d604340d489451476535c08a901a846b1c24145823503ae131c13b844b09fa2352145c54f03ad09de0868b80846b08d413b8c3a846b08d413bc54503ad08d60eb8b850b0230f20ebd34d046a075c6178c2d1706309427c84ed04ee0daca338b1484ef47bc61388290e4630aa11ac1d7269a30bc616934d17061b4c5d58c2309361bf4a1b941b01422c5461384dd1509075e8e881d7269a2e0c1bc8c2d064a224444b88170eae4dca0ebc1d7269a30b20ebd34d1706309479592f481bf07dc2db40a1a5da037c11a846503ae037c2fd942706da4e1404083bb002a0bf433786510e0249241e682ef04ee0a2c5e393290142485c2bc95cf1351075e06f8015038105d627c8d0709ce46e206fc36d08b2123c58e82fd2ce2125406f817528520ca40eb88290ba21bdc4408885104e1d5c8088bff0352077e1ba839483af19bc2458c9b035242b49ec918282eb19bc24589af143614948c240df86da59c422c848f05fa19bc32880a501be109497781d703be22ec0ba886902ed12561b68459091e125417e866f0942037c58044a1891e59c458e82fd094214f459144a189ae20a429e8b3888b311644868464892b14cc22c890d1639119623282fc891f1cf4aef44658cde1aaa22cc45905fa50c426b85530d722eca22cd3c10d8611642a98b3918b2305a22cc45927821abc36682fd0cb21c9c337836d0c5a1744355846523aa403440192fb053221844408cb50a1e14440ae8cd288cb4f0435782fd27520db4328868723ba189c232445985fa0db432896710a961162232c37d284511663668659048a116431685d108ca2c5c194823329c2534ca8b446586ee316469c8465164d116661a8c5916a110c662c8c3885fb0bf41e48431067e4bb4b3895df020211642408553136e26cc59d80c119cd116621895df02020bf41e4854b0893154c66a44338a96352a218c2fd16390f261b6953f1639026e04d90a50abe428a17ec3c925da0db415586670fe652540d98233290e0a44b3882fc884f50a4633440b97aa07546ad43cf89ce341a0dec55703790f261b683c9067e41b404085330aae037c61c82c5179d0f2629992ed079214f459d43c9867e0f2435983cb858a2da21e4c33f065206a42ab94290a4a0f0c85388e121a10f0e9ec836922c50a5e15291ee83af01dca508296806f196401b40c18d9a0ddc15c83291aee2614b4f8ad503ae04ac3ea8879038e0e4cb6080c10bae1e721d6c3750cc50e8e33382c701c608f438386470b2e0aac0d996a327560174a43829313c20a420ebc2b906ee1164989401183ae00421cfc32514410dfe09a823e867313e42ac400980121eb206fc00901bd0046004801081030024040430180121642175c0090bc90b4600482d085cf002490942af80120aba159c0091a75090e004844884830024519423f801222220f4c0090ef5079e004890483b7002421341d78012075a0acc0091201055e00494f28217002447e40bd801208fa05bc00911d902d600488ea81570024471408580120212054c0092bc101e600488d080c7002446640618012128202fc0090601017600483ac809f0024460404d8012216a025c00904850126004815680570024015401d801201e200dd19323b500660c38f72802f199417240098156006400b80b50092012c004801d13aa006c2f6804d0a4214acaa280bc803b012405a8019002e013c02584db0ae2116a004c019001202d200dc049009615d422d4019802e017c05a94d710f9005e00c810b002e1c9c00d815512c1006e00b894f0a76256a00cc10b016a01740318019092608cc15586672665006608583a302b2006c3278143016e005c1bb80a90a36228c0858727003a018c00c93490e3a49441e184ab02ca32441e4401b8216373405a4019802e))))) (q (q (q (ReplayFast.packedGroup 6 0xcc75f80411c7e0ef4917890f004e58540bb404180663afc0d195cf245e243c013961502dd00ce4878118803b00cc20280411d1a007471f813111ce01e40fd82191d8e395c0288ebf023621243c4811d00a7243c6fc405180a2140200ec03300823a3400e95f11bf2014c75f837f2bc607ec10c8e2900b2395a029c01d2be2046200ec03300823a3420280511d7e00742b38ec280a3036409a837f00f20b340fd82191d8e39ac0298e568083087c035401d89ca00cc2028041098e0364028812f05ce01e400e82cd1d1a3b1c0fd82191cd6395c0298ebf0dde0fec10b811a806700cc027c90f0083046475f4033809e38fc17f8e8d1d7604d420380331d8e33740c58dd8806704d406180510b12161c10783f90066395c10c801d12da03446ec8db9008200bca54807d00aa1d3406d81128067083c01980552bc657c47148df900b3016408e404f85fe3a3406a8ebf080e07a4027807f1d8e157410c8e6b1cae4dbc029c0330b0a160c029805503621fba06ac0d502620bfc7468ebb0b12161408f82cd003a39ac0fd82211d8e046ca3b8846823f0fdc09885870b0a10241fe8ec71d72046cafe884680d7101406c806a823b16242c182d9039d046e2c285830dde083c1fd85e0823337e4070c4b71d85026675a84bb1d8501fe109804e80ab135475c804700a2014c1f7961680a7161c2c284c709aa3ae41f783d480a3014471f811d1c22048c6fc81291d1a04ac75f81191b460b8a028c051077a384408d815b1bf101460288e8d024a047c6fc890f1c21014671480511bf2046c70881271d7e368c19980e301e1014602a805300a216242c381671d8636e403f890f1c2204840708ebf0e9a1d9caf480991d6a10d41af85711d7507ae81b819d1f2d071e0ce8f88837306e40cb81931e9d06e67b1819d1ffd055e18d83888293195ca8b40a386ee343a016cc072d8100166c593491b41000e0018149000a00b408084830c8a11345018c7b04420562016c5930292001400181c703d6028c1d89551243600b43a08645255602543cb86450b9e1c048eb883d0f4e360c113866705c900b6322842d02ae14845be8a4d14a22bdc6d0802d07ca31a20abc4830202055c5a091bd08ba46d20abc1010906126c0dc84bd09ca50140d5866702ad07ae0018149000a164c08087d0838f000c002859302920284b46892e8373202c40492fb1122475c8e38af682970aac1198b86829314144b040fd8f0621e4505402d839218e401692c281f704043a4400581f60014001864f06ca38640808870800b03ecb95800518c6028454a8fdd18cd03ee0028a3100060204ba985210c6a5cac38988910f6a021c0e4854928fa2eda043c54915690016b958005010e0cf42e740878006001404380f986ea5a72043c593085a2ddc5788bf3147a28e431c802d25860cfa016c30904560ae424d85830dfa0a6c14e802d1072503c1da83b30f6e1ec407d87a509221e0c07e8d8326160d1c0f581c702921dac3ca80870e9d00b614e829b061218e41c5832729d203ec3e683b52c510016002863512bd0016050975280071524b9587ab0a3e126c1db8003000a03e40a584bd09860d8411b80a1082a1bf401685d10dd206e497d9347287a191c16b87c51b3d00b600280a119fe5cac3d5851f0006001407c814b0fca0914524802c8373160c449878524d60adc5fe414b86c208dc050851f076e18dc20a849b0b8a160c37e880b100a202497d87f7268e49ec448943d2872183c323879b038a02540a1826926ce214c15a86b70f0609e42df814b0b8e1b745fb414ba3a2366207cc7ab2e56001405080f918d2000c4b8824512ea00b207cc005000614140dc85950296222c07c80a1197e47c438941b982960014b958833287a06e40508cbe83730ae4991414bae5600148b38505014232fc31a91f10a2d021e0f88762800b000cb9585830dfa001424d8087133e266c5528c110c72072415c822b0452052c996824f04a6083407d81c7013203f43b582df1a1a1e543db87b102924bec24887830b3a53a41d9874f0ec60c340f8414b8572072424d87a30f6a1e0416d86eb197903ee11582b9039218e424d875f0ea21dac3c881eb01f608c412987a30f3e200c3da878109220b6c1a394e902960c0c0f8859d03720ecc3a641f18b6607c2118c1c7013107ae11582b9039218e468681eb02960262114c5d71979071e03f841f0775021e002849b2e56105431b83b70a3e021c0e381c9051e24d441d84e50ff210e42348228838f001454a80f9a39a5caa043c087012f2b6c2978ab4810f18dc0e48087079a312a002c005197a015e0ea8ba6800b000cb95800511b6237c0168af706ca2bd42e88af12a7e242a016c51f076e18dc20a8713244a224c44892fb0fee2024a1e843f2c9211640e3807f07f202fc9784005ae5600b40e4828f107e1ea441d883d0286025440687b924ca51f407c8bfd06ca05da001c005000618b4b9580571066222ca0f8aa5014255bc65f4057800a126cb9585830dfa32f43068ba6800b151437e972b0006126c42b851f2686105402b80bf23aa20cc93d879b10762034932845900fe20f43ab84e508d2232404b94290af20aecad687670ed230dc0cc80050d420b5c124400583460fdc31685830f061bb41cc86710542498c3ad800504610aeeb9580031fba025a124c2d529c1) (ReplayFast.packedGroup 6 0x79c08482010af203ac8ee86150aae5a2c8a380b70afa13d4b6696d329220ccc1c48d230e320594a4683892d7219bc10e83df000e002c5458adf066e1214131400b8cde17a4133800a8403079c8ee861501d619bc0af82010ae6009a100c01303f64c7c3a1410983ce19bcb458109035a15c490b84da8213477499b81e72d7204240f741fbad72127c9f684db2c7215da0f8c37b064a36ba0f7c49f27da136cb1c857883d311b439041e78cde0786b4580eb077a573c48991ea83bb0ef4ae7857a83a3196c6b741cf8dca5ae400441c785922c340e882f5042a168209ec35d02b604f20ddc66d247901f603e915b099640ba0d8c5a9226a0e3c881418f82ee3d840c5906082ef065c0c08f6e82df064c0cb8f56827b0b1c3784139867e2a3c1628a78826353f49198692825714cc64a4125a1ca43c437790f48207290428a406780ce5b945eb4067824a2ef40338be30692040c5f441258a722f5c0818be9024a2f9c5d58bcb0a922eb2092cbe500ce2f8c0818be90e7e19942a28bcb0e621cdc35a837127522e741aa85c5253654e45c4893f0616050c2254067824a2f5c081810117ca04ac5f3810317d219bc9d38be10bd2173469b893f00ce04be1b3802680cf2f94582833300cd04ae5f2812517ae040c5f4866f0e7a1ff4a1b8be10bd22c1419985cd00cd04960818be902562f9c5f28125127e04bc9f38b88825f06a42ab8677075a2c143ee906d0eaa2e74a1484730a4a15b2092c1250257040c5f491f50aae19bc3b041278e92009a092c0a117cd040e2a98bac80e700a40398777163901ce014857c80c34cdc1f24029a7e600a49d181c080530b1c86e8028806b0b1c07182f50e520182014c029058e08f41d18356805301cc1638103024e00a417a85a12092088ca0040298206049c163823d06ae01ccb2a8667058e049407180350b4e0a4409180b529ae00a2030c1c302a20182093c707047a0c1416383570cce0b94b2a83d9024e04bc2d041038e0e08f4341868f0cfa0b1c90c807307e6040c05a81270521040e34180e30e4a1d12039c23d058e0d5c09580730e0e168409781030cce0bdc09e965505220c14155808b02f104be1638357243209e40dd91f717be0e8c0ee412b80da0b1c07187070cfa1a3c341812b02720bec11e835707a602bc14881bb23ee01849fd412b82061fea092c2c7024a0bdc0a082fb0436079a092c13b03ce0b1c093813b024a199c11e82912caa4eca093c21504220bd2092c23f0247087c31f41218cde2efa08fc46308ba3e7208ec54b16a9046e6ab80031b0d04660dc819f034206647a2402b9ed20674802400f82325aa4199802b2c9e046411b8357059e4f4cb5486b72e2a003c3988cd1206a064c83f400f8056003c05081078ad61d2a035c573296900ae0158119046e0d5c16797150d7e4a040e0402b823208dc1ab806b298e0b3c04e802b0142041c38383a904b2199c013872f0e8504660ae806a82271c842a48d18820f01ac0ae944c81bb120406e406b846e293c940806b0e86009a072d029033a3e1a070c3bd121e05e200bc703002d034606887de81b7071c81540d5a2de12dc7f040d1896e3faa067cba5077e10142bb4033806647dca7340c586de009a061d4fb145e1a6205cc1e1044902ce37f8ca481531b6474b40098e0a002204cc72704ed01fe5d5879880fb041c05940798702207a035c707178d016e37f950680b30b1458d405583d201e42bb4053a08a064c8444051833e06847a6404d8222045425180ef07d1009e0268027207a4f2c0c995eb210101362ec8027804e42cca82818d030245cc840827f05e5011e21a80bf231a57da013c0272316463c25b890f1fd1009e8c78027026257c47f484bb2d1245ea013c0270ae2461c2ab8131098e13d426a918107d61174023804d011a031402880cf015222dc11190fb232219cc2da847b273e0f5a023c0270aae15c48c384c709aa4604028804722e605740cc9080808f450426a9181004e13d4263918f0ae2461c2ab8131121e3fa40928051008e02a2028d18f2de63c9a023c1fb121e3fa4018845d097645ec02380c50172446413f8f9a808f0fac02387512df21fa4216839d1749009e6cd805109aa46048c3845d07d6011c26381311d9e48bc078890f01c63fa401888cb011a03144ed917b07a21ebc1b49141004e049402d40518262044c1d59081003e58144944027a2820804105820f004e43ec88c919100a245ea013d141040e43ac8a08ecf0402082c10790fb2232009c8c8405180a20394073827b04f2063a028c1e9076251a2027c66f2941010664a85211975009ea45802704a900ce37384fe803b00740198e3e803b0104714801d03263842020c01d1c220674af58dd8806700740c38e10803b014c04c890f00663aec00e8e7d0b0a160c027813128924f4c02088010f1a0144763820d07f219cc2ef4051803e00940138df91b46015474682b304160474b298e568083013c9e9801f004a009ca24813100a238a44878df91b461de40208ec700aa3a3415996532bba395a02ac4a32bde07bc17086e72c1901060279449121e37e4018801d1cfa00cc75d80c5041a0154020404f80a238a44878df9003a39f471f804f0ef209841c882d306663a32027c0331d76161c3f5804f26de131c26a95f51d7101464878df92b9e01060708ebe8067)) (q (ReplayFast.packedGroup 6 0x21ba002c0e9000903d62598f2122a503a600e94370af603a427b81350282154404f820881d30074003825e800b0014050801d286e005401d80e9076e10b407a8a9518ce2c847ee81c918c6190c3338131105643ba07ac5cf079a1e5a074c0150076362c01d96d6800b0074a1b801500761c240748c5516da32b41ba864f2d16108c0028d2115f61b44274893a81d30074a1b803b01d22cc4928864f2d16108c26b8b4d15f61b4427481650fa211543098b7681d303a400a80f5197a115cb4f8c1081eb005401d801d24a2193c2118afb02ca1f4422a83b123ae20f43dc80f518ce03e419f40f583923f74a888c6281d30054050801d154a2a54327968b08460dd457a8ac315f61b4424c81430f02565a05ec4d7067e3514b4e8acc81772c5c61a8c391fba02845434079803a50da01ec82b078e595c061403b803a4d2201cc5cd029100d619a885e803b040400e803928620d9401a4039803a1d0419f8035007200ec050803c80770ddc38d865904561cac21784d30d7a52143cf885d13261f3407a403986ee00d438d8741003a0cfc32c803b007208ac1ad80370e5610bc80f84d3290a00bc3cf899319520e5c1c9932d0ba6175409480bb08e900e601d854b01421d0400e833f07c60ddc01a871b0cb22b3453d86d90f0e01e401c885d0286277c33c866b017a286201dc0a1003a152c3a0833f053e2b34003803a806b02843a0955d020a24fc2c180e9003a5974357833f20da135c1be86fb006a2a449e18a7b159a5b6436c82b726ed00d64968abf2d1600d2082c0e92cba1abc00e874120da04149e1854b09ae0cfcb4d8bd0820b1d0400e833f01d2193c269943081d31d0400e833f0cb203a4082811d181a08ac9188ba2823b041400e80150a963252082c01d020a005490f41058e82007419f80e9085e0074a1840e98142007401ec553156100ee2a88abe806b152c566401d814200ec3a080e9003a5b34082955d127e1b3453c837b006a298401e85c52d8221e48e4811c807b0dec366803d113e04769228661155d00f615b837b064a516457286cd0df61efc40b803d062a24848bf84c929a100d65478a7906f6557449f832528b22b94335823d006a11fa082c741079600ee05080e92aba007449f810506fa00ea082c0e92aba007449f80e32cba0df4aab94d5114252bc35d40e986d60074b66836504160ccc1c480e9020a04740508a68823b0ca436686fb2db20dec15b8321113d04160508a5681d300741628c590142295206ec0a1151d012649f83e30ba222a41be955729aa53343b2878b1142227415182a106524bec3e48a57115a166c096878f10b2072c0da834080775354356878a803b08341b2820d0076080412287412d9a557400e899108fe183c30b8049006b0374373831b040a00d2058d3ff264a07dc1ed404980921d04106801d2c620dc44c8862b058e00ec36680b1064a2fac3f3926c8163083400e963106e200eca2c8741002a10ca024c741041a0074b18837108fe050c071965d2aba00ec6bd8ca724da227440d80150f36350a00ec7412aba00ec36686fb06660074569804901620ca489e8b69056e03a46bd926d2a32227a074c2b706521b3437d869b095e20e2058cb0916ce2dbc192945880931d0401d955d003a0ccc10682450e0208f43358b6901621aa43588717040a1f0c1ab82e50092047419290df0392152c6a140b18e8200ec1068b692cba0ccc10096cd016213940f886610902137c66a40b1864a1b3405886e701b902c6392860f2aba1bec38080b11fb603a4082801520d616fc0f2811d0d4a44f4254913a816302c42de8234841b08043a0891d007700ec1be829f0402555ca6a88a300ce1d5c324839306525c14a488af884030b141bb822b041a196414f955729aa228403382012ab90836162874116d104ce1bb813284171d041e5891c840f0a7c1be94d4840318cc30c41fb83e60db4050832906ea2b140d48d77072a2b443ec881726d22b241898a7083e735146c0806683df30e419f8375057d07a63ff8cd90a9633fa0f3c2c5187107865018da70c86005a0c3c5eb255e4a841c38b2d1835042e85692af2129038635a93a8801b003433f40ab81c215a2049cbfb15ea368449e8c66800f024c003914723ba1a8c075933703ba07ec2b883890ee9024e003849f2d9a15d42b791dd01d65ae40f780ed02164cdc0f0868f228e0e240f94007800e024c2bc95cf01d5024e1de80ea800f001c05580932d9a1d0c00a838881272d8c04940ab800e0d24049d147071100ce06495eb1a9d001e003837d00660dd41bc9147172500ceb668a34800f001c07595eb0013057c0f54007800e15e427b80092c12412411191dd165e2da46cb833e80170de45b440098af213dc27a91dd01d65ae43e3857d0c4e186c049800b029e5a3405581632dde002401997028157024c30d86272d72061c05582f912365c0a0c3c37d021205b62a98720821340ac0c3909e8017001c080874116d2001c19f94470901001eb45866f03ce03ac8a391dd016e054c30a86270c36042410085790afa13d427b8d232d9a5b4c050949107122b84199800726a623dc38c84e12e06246c0fb91d3043a1884ba2845103d20cda003c1e723ba1854b4580eb228e042410085790afa13dcb6696d329222b841c480a10cde001caae88c510a22b5ca43816c800f) (q (ReplayFast.packedGroup 6 0x540924129802a0494005800506e22c74956848b01421c2c3e384f90ab25884af596cb16c1002e1b2800b06e204943368a0680170d9430d8371000a049439c873717421ad439d851115ce057c0328559052a002a092c37906fa299a051c005047200ec59b8b6516322ca40518a5e823f047c7cf8467232904762c689ba82370df41ba8c6681fb4bd444b87570a7a125c5d9405f81c65cf402f96a881e719bc08340dd936a52da060c2cb25fa0eb205dc31d0fa5024632e913f1f3101e6373865c80cb001458e403b800a2c7401cc1a90652001401c942900f100e601c803b00ca001404893d90a66001416988e1014255748588851003a156c04591dc80f300e403282d300f21f643da8817239e1bdc35080bb0a6617141698a9d003902eeb458b53002603acafd92212e9a3f6a03cc03b0cde019416981df00f208bc1b280150a660a5c00e40798076077c03c80a10072030406e80bb150d037601d807903be00e406082d32e0a007405dc52f01750306050968b002a2a0205dc03b03be01e405082d3000a2a0c00a97050182007201cc539014202ec00a81a9065200ec0328039150a0dd41ca87d9102e4de455d831301b900e60d483290076019416980050cee0a7c3198fdd00f200e461387d91832205c33486e32cf6171417e40bb83520ca405d80a101e62adc02c8a8481e719dc2998c2281bb2e0c33b8a6e818314641e190d081770b4c2999705003901e614f839a8077586403280790e7606a419482d3000a0284a1480bb0a4a14640608acb153e0054b4580dd09f22af437f82b91d3a1b4401d40c180ca01e439d82d3065206a400294290176146429286770d66193c06093d922760d940b581ef2562111a060c005214a427427c83652d1607ba05dc0050786429a03cc1a90652001485493d92852459201cc6cf007101960d4806505a600141b2942900f24f641948369227501e6002942905a60ca403c40658142019203cc00500f24272032c53f05a601940ea8b9280f3238485740658cee173a02cc14706ea251a01dc49901f9007600e803b187630d402c8c3f000a0ca405d80a10c861cec3328a8702620724872942911c243c202cc00518660ca436680a1150e1634153940f0f6a1ee43ec8885072a15848e7403b800a0ffc0028b1d08160e1c00283331a320d940509365007606c486e86b12cba19340c3403b86ca02849b280052c425b2ca1995eb0375007600e803b00b20ae468c8bd1281e564c9854059803a00ec18485c5122e072431c833d2d3e3f749618d7706e60a644f68065179d00ee19e81f2803b0cf400281fa801b0ae43f09435281e0b1468e4005800a19b4002801d286e0ccc060800d0076506c0508bab2522060c7568eb100f201641b28e19011224c202cc33f16d21b4c9ef81e700b2126c09c869b0b1e0b146134079803a0014a1b8333018200ec0c18eb11d5a01e404680a117563c8c0a480f2821b04ecb2f40f3867e2da4369813903ce0164126951c8183030400240d1a06a42a40bd907e80f3001403c80c1a95a345a03cc00528360034b33829900760074a1b80a1067e4a8c2f59709269a05241098b6903060454421903522d6043456e94ef1855003601d801d286e0284006829901820cfc03c814914c22c6ca778b0881830034002941b0e4e007438086432a7e0d243328d1710960f743548221018209e42db8598818317bcac584090afe02f60b4804880f3003414c803b000a0074a1b80a117564a8c9a681831d5a05245b4833f0272079ca77861e801b00ec002941b003a50dc05081e1011a0cfc00692511c3201e46c7844f01e601dcacd840907fa15fc0f18363024a3b4c02c8169049a2b746d5407982d615f202cc05916d10036002801d03c201e4006803b000a506c00e943701422eac0608b5516ce147c1db81830179030619f83290182350c28f8cb681830cfc31b83b7273a02f428f8d4b159619a437182050392357a05ed169234e566ca2e966a80f3007400281e1001a00eca1b833f0666213c8b49161086a3c8a006c03b003a50dc002941b1756329c6498b2b0b064d340068b68807700ec002801d04e215ec2bb816900f24af4585804880f300746b080048077001400e88be800b02f400280790076000c9f440bd8a960012024c0d10efd001600e8129003a50dc05080c1000a00ec0f980490c8602f408d8c3b150e2c5c366844529bd046e01d800501420074a1b804903e6046c26b8acd023a0c242e2956882370014050801d286e00ec0f980bd18b203e62a98b34817b2d6c5688c3f171a356a024c1f3017603e40f9837d017a046c1038048823b04b464a40c18142047400e9437000a00ec0a481f3018203e65ad8ad1187e03e46ab40c18076001400e9437029207cc050811d08d20df405d80bd299a27a44f280c116a902ee05d8c3a82930074094c365004d046e08d8b5508620cfa08ec03b090628bc002866f003a54fc0a48571286e02841b2816902d6307c08e80d102510526a9f801d286e00ec24180050cde15ec27280a106ca04a44bf811c825304b40948d4916b62b441e68c3e825b135c5668d45079a30ea094c12914ba2c5c0518b3482531b344c291cf186a2a1c2568880823b323c64c8b271302300c0608c94820b15f42bb8a0318f604fc02a40e99e4645a421b9156800b001400e934f02be) (ReplayFast.packedGroup 6 0x18ec3178ba328d60cfa060c0a1057212649d88bfb0dae0e0c2ff40a189ae028c1628afd0142153c57f40a38eba028600284d701422c74a1480a3163e2be48bf937128f5028e26b80a1163a0b1429e8afc8143135c05180a1017b1b94b669206814717cc26b94470146152c58080070a7e2c0a051c4d7288e154457f40a196420b1458740978b4a1dca048c3670849019eb2a95eb0afd010e0218a7300ce29e404b81010141019e0028a7d012229bc033837d0dae59da033c00514fa019c2908a710a5629ac0218a7314fe04049d4866d114902860028067008629cc0488a7d0a5651ac5354097812215445374091800a29f4033804314e6001c2908a7080cf024453780670aa229fa048c04314e6001c5388a6d00ce151c53f4067808629ccb66809100ce29c422581dd02be25ca033c00500ce29a40a28a7c80cf019c048c04314e601e6b66802680cf010c53996cd06ba29542aa8a7a80cb5b349a640438a7a29b201ec00501e500ee381845b015a1cb4210401d800a0312006c6672a2a0ab40ac400b8cce0abc4a8400580ce00340028b1d2a82007400585aa803b00f401d801d0142002c0328533159900f6050801d007a001452f800b106100f63379437007a019c00e80a100160a94566400d80ce007400680a1000a2ae403c8abd00862afa03cc01d01420034033873b0cea296c01d8abe80cf001458e80670a62019c00e80a10016001429f8ac480cf007400580a115a2001404b401d800a2c74299800d00ce41b40028b1d01220074005803b0a7e2d6a00ec0a10016001468384d71ab60074b82934918761d2409980791a990246836800b0e4e024426b801d036a02f2048d06d001600ec048873b1c322c02048c03b20da313c0058b5511f223d458b8375025a2cd2033c005163a00f400680a300ce0f041b5800b01221b7c060822f1805030600586ff0456009c1778c951a8a0cfc1968cd680cf003401e8005163a019c051c00b0146135c5a1853f16b61b9417792671601028e050800b000a00ec00e8d07192a1b0c05180c118760d940948dbf067e0a7c23981a9030e4444491810a8253002c01d87328183002c01d80c11a6a3534099873b1ab5030615c803b0181028e00593490039024607180051069019e0028f251039010e00582ef23e900f600280358a662c72006c065014614b4005800d006a41b401e8b5116b6060c0218b550e7619943e04043863e2cd201ed06d00cd00d6006800b026200d4006803d0142002c0218d45159a325419f8473238a4e244058601104e35ba021c0050e92002c177403d8016001439d884516b500d600684c70142002c0028129012205d43218675007a2d44593803509f2010a0bac4c7001650dc26b8b5506663464275829522c90246006809082630b4c00e4129801a002ca1b801d16b50036094813102ea06d4005849905a6028456681b1001a35342c28fd117a106c60058c9501422b3419f81b117a106d6361800b257a356c05082b900161cec56680c181820cfa0bac13102ea060e83684d682eb131c09881830142002c00284e7159a356c26b8c9509f2271c39d836b067e11cc14f8175255e444a0d8c22b053e4acc3ac87cd038a209c91f85c50cf5060e324871f09ad04c69a4800b05de00ec00583c116b504a60949705007619240058c3f162e0bbc38f4129801630ec9f38d5a817b002cb828c3a814714dc032409185a6019e005801c807316a40d8838d0722443a01ac00b000a50a41e740158a7214cc683400d8d861924048400b800a2c7401a80392d1604a40d4800d0016179c033400b806a04a4006800b002a5a2c051853911de2d1c5998b1511e604b2051c129001a028429e8a5880cf5a2c211864f000a1cec27c92512d062bea006c03500725a2c0508129001600ec0068ab10a6a2afa006c03b035200540068c1d00ce0cfc23780a280cf00ecb4584230c9e005405080050e7619940de84f924a24d2457d813102be31440e49090801b00ecb4584230c9e028415c94e901821f343e5833f25f61ed43df87730e761994277884b24a24d2457d81310d620a140b2800d029e090c1d891d700cd028e32d8d6f292e198a01cc005025200e401d80a3166e154c5b240a3807214fc01d81290a7a2d0201cc005047200d400a80a1001600e46338af5149233f4522812d067e100405b4039800a14fc11c4035806a00e44478005007608e429f9520807300d432180a10252001401c873b2a822c749a48723007a13e42f381a9017a369201cc129002a00e429e853f168100e605080a2806b002c00a8183006a001424587490712465a01ac005002a02840948035067e00ec5af8a611636091c5b44035802a04a401a81b5039600e41178b10839708bc60641b5800a08e401d8b18806b04a400580050dfe06d4115829f0c66072c11c803b166e2ca432d928d082600d20e5c633053e06a406083ad2ab20ae43ed882710ca2bf20dac015014204a40da8a63007614f455841b5800a08e401d8a5e830704a400284a5007626ba094c0050d2e2114a4886150a1e127c2898617016e0b24002906d0916028458e81292c4220bcaf596cb123632720a4c631080504b611586ff0cb611bc14f8d6f0c66217c43387c90f420cd43ab885506825bd4209841708360e5c16182c118ae0cea094c0050671002e00581290d4e)))) (q (q (ReplayFast.packedGroup 6 0x9cc00481b884e702dc0129537035a09cc23e864a823f06ac2b8954f016e008467e9605023d0b060758cfd0a9e005215fd1db010d0ad613882b1800e07a205dc29f01750386b6680e10e6104e6696854f19f1021e09c82b1010e003429e8ab4856304e4043800d15b6001c09c8087001a2b0c2a78ab48273021c2a985510a7e2aac0038aa6810f04e404382b10239021e09c854b010d07761ae8026827304e40ee82b50a922aaa15ac53303b904e60ee82b503ee04e431785210a92206454142bba0b6064c84642b58692077415a8545154d0ad62a481dc83e30aec38741dd856a003668181f1008600340e7849f2752010c0f881a91a0614f40ee87bb14b1003629c8a85073e003215dc8970eae125a0f8c66d163a340cb6682a32522050c452804327520aec33f8aa1115607c215dc0430c7621d411742b580860ad452e8acd05762b14b66929b00390aee18e9154856b010c9f98a87058a2b32158c55315510a9e039813d28110a962a98c6c851b0ac4968421d8aa627420eec22f150105be0b78f6903323e820b7c1a1032e421a015c16f005503fe0ee840c802b03fc006c00d047200546168bc3057a0a340a1821d0a4e0dcc44d400d97860a340a18015185a0874a10851b112e003410e9499067d0a8eb66844a851b0a34b6682390a7a3322146c015185a0874013828d06ce2afc1ba8bc3057a3612146c4d7002a30b410e8bc30666027c41b87ba802b0a8c00a828c8547055407f838711190a3611c81f701ff03fc6984229ad9a4d2a0fbc1292d9a499a094c38702525b3435b866d1bfe07dc1378229247909beaf5935304a108a609496cd0dca13f435b90dd26a6057c43f419ba29a3e540cd903482532c7429c812880e70d7403941f78d6e3f14199412982521b9435b838721ba37fc1ae815f0666027c37284fd03ee09449a9832a83ef1b94b668bbb06f20422094d3f30dca0a940de86e5054a087411483250dc607dc354936b05461f640ac87b517de09bc0f7828d02510a9615282a38d6e0d8415193b6854b1b9435b90dd1bfe0d74199809f02aa057c15282f1177206a428e90a6854b1c3c8ed851d156d0a8e3968026853b209c3d2829f0c16180420c841f2dea35bc5bc925885230a4460882a3053a001c34341f1852230445ff86610a8e14ec6028c03000e0a4460884d903e23032148c2910cfe153c5ff429185220a8e601854917fd0a461518c0b05224772151c6e528820a76602853d17fd0a463378291018a19bc573842312ce186c9488295163a46ec5e091bc8523108c30d96cd25224e9c60c822f17fe30349bd867e823b093c14d8c3f17aa0af408e81cb05222d6c01383671b0a2b4214dc29116b60d7413c82978202009a148c2d308150a3e2ed8d5a850b1dbc1fc87e284f72bac05b42798486009a069c0d3194614ac1064019833a0062049c3f107110016002809283d300140f44041800a010213bc0050b5d09c6002932e83f300140fc4269800a2f6a133c0050b85034e00280d284c300142d1425f800a35fa12cc005060d09560028c2884a700143d9424f800a5a32124c0052dc5091e00292e2848700143a2423f800a27ca11ac0051b1908c60028b90845300145e24225800a332a111c005167d08860028af2843f001467d421d800a34ba10dc0051ae508660028d3c842f00146174215800a3562109c005187908460028d08841f00145ee420d800a35e2105c00517f908260028c48840f001468a4205800a3682100c005194107ee0028ce083ef001469341f3800a34ca0f7c0051a55079e0028cf683c7001467f41e1800a32fa0efc00515ed075e0028cd8839700146ae41c9800a35520e1c00506dd06f60028b4a836b00145ac41b1800a29920c3c00518f1060e0028c9682eb00145674159800a2b020a2c005156504ce0028ad882630014549412d800a2ba2094c0051a3d042e00286c8820f21dca6281c281e7521c4d440d581aa45c206fc7f5031a066483440c5800a041a060d08d032e3ed204bc07d09b619fa006d6cd001a025c060929b03ae3032006c0052d9a0314295800d0081031606285cb2d9a4a6c80b40c5ad9a0d2468380c5253630b2062c49b061e1b2ca2040c1857a0d243328703012e510436586e324f20dc406083e1018a18ec06f8abf1a4a54e464f82ab06463b2c96f85c5266e21043018cb10b71037e1a480970182172a062c5cb0cfd0306295867f0a9e31da01fc0a10572126406086d101be00fc06240df8bfa181c1d240c58df2197c1a385f723c900fe0a180c5007e03041628539163a03cc9498891102e5bdc1a980c1014214e458e86d1058a00fc062814301e612641d28585098e153405b85110a26338c35a80de81e718ec31e862f008603cc2a69545172903ce7f38a8d13cd031601f80c10da2028415c86f9093203142fb85f910da224438785210239031601f80c10da2028415c849925260e94448888b0c0e205c24883412dee04742a18352807f030416284e90da214e458e80a10932131cb6680c5000a028426384990a722c7406086d109d20b1407982b90df217dc436886b112221ec387803f2ded03ceb6682b9018a17e41b887370e6a186cb2040c5a74e0ae494983a51116181c2c28ef909220d0414a837124f22faa060c539163a028424c80c12d9a4e9c8f48499098e2fb42c286db074a) (q (ReplayFast.packedGroup 6 0x9a2029c4fd0027005c009805300da47aa029c053002e004c076849f27c2044403a91dd085202c499a40538586005c00992910d1a2c741678558802f03cc27c95e7014e103cb368135027e005c680808f08b5005e24f86e509c60b0c5d08703002e143c0b281db266a02dc16b80530295005e16582c31742032400b82871351032604789a8814f13e424f82c317421b94af3870302460b849ec813702ae05e421481db1a46580c184885102c2029c12e80c9021603c20bcd1dd09f1055e27c91dd2bce05941a684f9093e076c691960303860c2405b825b00a611040a5c10b052504de07584f8824713e424f86270a1d03ce161929109f10326079817880a70d2c0df814b0385011e02381930245011e08c807b019204dc0be864b0aae0544029806b14223ffc820903f02ae0fdc08e8553096e3ef40b380471e1905f61218052826f01ec08c80c9142208a4a5a81af02fe04dc0be908482ff08a403d8119019252d40d781371422064c82084b71f79048e03d811901922844029812300d608a484281af026e05f625b8fc6824701ec08c80c90c96070408c807b0192014c03584db048600f48428a11019212dc25a8fc72106059c09195fa82a3014c2ba824280a7014c0cc815082af06642848a108237046c138817c82a32574844412998b63d82091c08f0625047e166806082134cdc1824019825200647a7818b201d036e09182808183027406080db2e723e2206dc1a1031a3dba060c3bd2d264f4a04ec0db0342067c7a540818212063413a405f9f2a45340cd8195031241fc1de90a880bb0204b54836100ba0314160813d038e017c039405d86c205cc04096a902a217741b0805d05a205840fe405d86c2020401481d9046e4864b548707051e0b7c0d98265038e530c02e82ed02ae521c2dd80c0810308dc1b0817f051a0b04040809d011e005a04ec17f01020a3c08f40959f0e062c0ce909d27a640a2040c31903aa487c04a81d50a9605fc1b081b3013a0a3c16c870705be0c6411b828d01021544108808f085603041d482fc812b0754366817f06c207ac8e88891102e224c3fb863b0e0e0b7c0d98411012a003437986f50b8a0994234843b096a10f20f5c1d5063202042a58b2705ba2e620eac361052e0d8413c4185818a081406281d5041505fe1b08173807a009a0b6c17301da09aa028c05103d504a600c818d03423d1a089c20d0a66072a07ec0fd001a091414f808d05364a8400e80c506fa0de410591db112e1d5c1cd818502fe40d48f5907e81fb091414f808d05364a8400e80c5001a453413f93b90c09027e80f820e807f08bc1a78290801b05b4089800d06e208a45e487c70a72027a006c72102da0034094831f0daa14f45e4400d8fc205b412480a106522e3c01f82b9013e361405e800d179203f41a78ba282db05b41a9431f818a0b0a060d4650181031633780c481af19bc06b431b989a0302049c093018101ce03980c0851b0a3406042a7854e0302005c00b0181099613280c0820b041406040298052030200bc0170181040e08180c0824f19bc093406180c20302061c0c3018103ee33780fa8297052c06043158cde330a180c301018107f60fe80c08627114c060430f8b3e0302186c4c10181000600080c0861719bc66342eb85d60302184cb2f01810aa615480c0860f252c060430594060302130c66f04c10c0e41280c0855f0abc06042ff92d2030217ec79301810bee337956085f30d1406041b38366030217bd4410181094e12980c085eb545406042f386920302178c7d101810bbe9f880c085d30ba406042e7a52a0302171c66f17f10b8619780c085bf0c8c06042dbaa7a030205ac0b501810b66b5280c085af178c06042d58d160302167c68901810b3634180c085971a0406042c98cce0302161c66501810b0632380c0856f191406042ad8c820302155c66f09250a6e33785ea851f0aac060428b8d1e0302139c4830181095624480c0849b0ab4060421b890e03020f7c6950181079e34980c083931a4406041bb8d320302062c0c5253500660cf8018801701dc005411f870e06ea060c11f0a7e030412a80268183047c29f82550392047c293855703ce057c15d8b070181079e08f81a90392149c86c411f83de079c08f41ef963a07bc0fb828b04361264b6781c884372c740fb81e718561d1c5b441ef8392182458e81f70b59079e58e800703de079cb1741ef963a152c003844883cf019458e40d78ca6333406b8454839307bc0e4854903cd07be0f78007043614f40f341ef83de153c0f341ff8d9a1b5c00a41b983d20ad400381e302fb153c0f9413988e611bc0c340d981b236a208fc99d0271046e13881e281ab09a458e40098a9605d2002c33d049e009c00280d5067e199c19e811b049e081426b801d1aa6327c3238cbd051e14ac0ff8705233a050c1f9800902f90356102833d0236526444584910b62047406a84d72876050c16040d5867a093c013800586ce0012045c20506660d4c0458af500220c641b08cbd0536148c89e408b89ae2fec15b8353040a476c44887b5281e362c06a864107ca135c5fd8353040a476c44887b528fa225c3ab824506660de41c98299049a093c501808b1e4503561028c09067d00261c48009000e047a004c24f01aa03ac004801481ab057c0ad80d4801302dc2bb80252a6e) (ReplayFast.packedGroup 6 0x4ea203ec0a50ca64f1404284690c3a19546d6829904da074c05b407580ba0614043803d00d901c60cc96d480db03f40134065846655cc125406383e614d40f140258056018c2398557004a1314b0880d32379018e012820d0562009402bc00b03f10096031961100c6019402b8025052a035401e91ba80cb018c02b8065043214e4108406580c6015c2a28533040d018e031800b04ed018e0058075005608a41b8822f00ce0af403188230a360d0a031cc370055015e01e934c805700ac02b82010a7a061a02bc02b00c6078401980c50016060c05e85450cfd00ae02b800b0056018c0368b3100ca0a4402b8ca3174e0c6424b882d154901b6032829113f2015e0158063193214840318065052201b402b807d00c6040403282910056018c01380fd09f5015e015806300da32f404b802b00c60194148805d154a1c4402b8070812f0194148806300fb0d7414b4071912e1d5c015806316621b145d34057834601c4015806300ad01c6032829100c60404039406d8056018c7488ca280cb00ac03189a3197900ae01580330026091c3878891102e2c74033952d025500ae062829100ce00ac05e93b10cfd00ae062829100ce0af41ba862f0056050c9c6402b80da03141488065005603ac33f402b893200aa032c53d00c901b603285490a7a3232032c065018a0a44033800b017a19fc455801480cb0314148806718de0e7c63b406380c6002c2a582a480c714fc6b34051ac22465c09c82608083090c0e44025804a5a2c020404bac420a02020c0252752009423486b52a8a2c7419c815d29660104398402b840247a45cd402580260314087804b0056127c0e78c0f0a22050c012847308de061c31793908057004c062810f00560984028849923d2030a028c9590cfd012e00980c51a5100ae00980c5021e0a54239846f0616061c27384992a66149c77988910166030a012cc0f05722ec413040198e1a021a005c007003202dc01295370016019401096050056057c1c4811880570e24028400b80da006405b80212c0a00940d5914702aa27e418b8063009654dc289802b04f6002c2b98575001a041c7ed938f040601f404b852b0449002e082800b016901b6032803d00da451c18c89f9083a046c07e808680db006401e80b70042581401281ab00e2044403640718712019601980652d9a0a5404d802680db06447d1819d2089006600380b7004202c40368019015e01c406684ff0af10066058840d0162116c0aa801880db02dc010806d015e116c0aa840d00335b341c48018816302dc0128116812b0df41bc820a80cf030cb66802700ce030c0648033018a00d41184067818600cc06296cd0c5e009c064929300ca225c14a8757019e068c2bf8469012a0ccc00680b101a2019c1954095806618bc9498893104e5b3401380c506ce021c04a81d11701033e01996cd004e08a41b883950c2200341b38086819300cc04d80070529030e58e80c30a6612fa061c013008247d458e403f80260314020803f003902c627e890f022a097c18a409bad9a0a8c0af857a806b00d404a809b0a921514112409b812a031413b4095806a182404a854f1aa1025600a8609058a2ea201ac065006a00541628ba900ca14f458e4015802a02540328238812b14cca6d4015802a029c11c4015818a026c61d822906e25b340588015012a009c1b384d70ee21ef4a1a8bd08163026c56680c51876025449e8bd0814f00f48fa409b8a8a005204ac21f042a1504336801512aa158a024c549043d0106121803d002500ce0fb8032807710d489c4033806606b4179803b02ce06acb66801305860124020805584e60c04178404180a60a4433f8041058a15145cc404980660bcc01d815b2be25b3415d403b807600cc0d681ab05e65b3400982c305ee015435b86b520920b6c12682af016a15dc0828301075e01240af86f1001a470a024d6cd0aee06acaa7822904fe5124015804900a714ac28f827680935b341488041058a221c5ca403b806606ac01d96cd05860bd402981e7055a030c0244075828e08bc12c4053ad9a0b0c17a8033035a06ac17594fb00765b34024403bad9a0bcc6cd9601037500ce17996cd002615ec9b780330076039cb64840c80775b342bd803305e64dbc114845b027609fc17f84fe80670bccb66857b26de0bbc11487030066116c13f810905be3e2a019d6cd05e615ec9b784770af9004e16180132d9a038417980330af6346c151936f2d72033c2be9351021a292c42684bb0c4500ce16180130daa1ad435b82f328920a8c0ad815f0de200341999029033a00cc7c3401784ae070a009c2c30026014c04a8b1d002e1c0c01d84f11a020034199861500ea026c22181768077004c0299545163a005c053845b2d0e045451d8565013600ec00640a78026014c58e80170a264cdc2ac4095974201ec13e80ac80eb41e42b0906080a7004c00b85110a26551407584a7085254dc58e960500562f040299003033a3d9a029c193032e3d52009c0170026014c03a80952bd6014204aca47163901d658e815f0ab2595400c4013816e08ec009962127ae004c0ae814f02a601d4186815f02b65ae400b82c30e060acc05382e50a1a00cc0068094814f5ae415683c506a101d605b82c329ae08ec1708a3a8027014c0098b1d002e1c0c50e8559059a110c0db86230a4e))) (q (ReplayFast.packedGroup 6 0x1d4c8e48273057e4a4c9d080a50bea186c922828f06e20be40324003802a0024014800705a6013c012802d05ae1524001402d8d9e152401e4025802a00240148007009e171401696c1005621ec1398753057e4a4c387932100ba4e8405285f70a0e041402d82d5004900a600a800b007d009617c8024803b003465b401b8022152c07c4011803a01042a58031009e006c1be8bd10022021c0548cd680230044014401b809e00c41be8053003600a602e803722e1006e004804f006200d401482c7276604f42a9857909ca006a029c009009e0df41648031002200d4014852b00560adc00482bf2d7e22442a9881705d22ea201ac21d009d00c6020854b06ce021c1ae8031009e00d42a98c12806b21cca944031809e30ec566887319ad00be07b91d0803b019c017801d00c600be0178007002900be0178549006100ce2ab8014803b015c58e40038066000c00e4005800a00d2008c01900ba014c00480108033002c00a401380260062031c01300c5015e009805680d3004c0a8406780260ad202cc01301150016009800480a3004c049404f80260472026c0130249012e00981e88007004c001404980261e5a022c0132771010e00982528083004c127403f8026070201ec01319e500de0098388806b004c63340338026336a018c01303c500be00981ca804b004c62a401d802633b200ac015003a0094075801302910096009815f04f100760098015048600743ba802502aa0e22012c013048600742068015163a55140128a3b026a1592012c013002a090c58e802f01b2551400e840d0eea002401285150c2a186c0188565091a01dc43183e700261b1c0064031802659b4b018040805f004c121801d081a0024017813505fe140a017c013002a5514121801d081a1dd40048b1d0aca28ec012810300de0e244318073001a0f9a012c7050d5e1ad424f83f4803b004c00a82430012009413f8109003a145424f8148803b007458e4025963a037c00ed3512caa36a200ac9610027002401980c3003a00540048013004a490c10a4025801200cc4858015009100760048033163900560048033163a00749f980250a4e005426b401b9552006c5d4401d8012004c29e8025003a335a012c52700ce00240199429250900763048c1c802b07c4033401185ce00aa007c90f02d900260088009001e14fc005837d070a08e2008c009001e152c1be8385158d00260078011002a00743938389004a00ac00493c52d6e101421180a500161314027812105f6035c1988250804b003c2168271002a007400787270712001c0124015802a0074109800f002206d462c8214804b003c1be8727098a014200ec05d001100562a5800e80230094004c00f001200540088043044200bc0d889f9003a05d2017c3252db2227c40b87bf06fa14a4490967d02b207949bc85c527fe04b200ec015002215240a2401983d227e411140118022002200ac009010e004601e81dd00d90026007865900220064004800f002a003c00886590a7e027c099401180220024007853f041200560038270802301143198009001e0df432c83850a7e08e40038cef272d002600780090a960df41098385187500260088087001100461be8659053e18cc38680370e560d6c217822b0faa2174017854b29ea0e5c1c98d6f047e020c0d281a701b9003e018800f00ce0314008822900165b3400e80e3007e00d400a8325008a0a7c046829b05c609fc026832b02be2852022c087026100fe0078079002100c600780112d9a04bc00e4011801e029c58e400f801e0074008812706ce021c1ae91db112e1d5c262829f011a012c58e8807075a109ca604011803a0044012c36702e50046007862f004a1c54445927b1126004421680870aae002c08e829d16fe06640c08610804b003c290807c8023003c043829f0056002c007862f023a14ac20a8715112e01a43ab8070801f03ec022803108d215f400e80fb0022023401f829f004a077c1ae800e8023011400e801100560094005835d058e047406d96a903b2050c417849d04690046022801d04ce0d74163801101b50116106803108de078a01fc0fb011a0a7c04881de806306e400e803113f2044a018c1b9041a06a404a80fb0712465ca5390ba803b0074033837900ea00fc15e80590c5e0284a4c8771063a526c49293912d2e22443de87d70c5206940d3817b010e089c301822d0f6a0e4c018831128564c4c14c82a1008a1b740e281cd03da092c62e8791005611c43a84059803a00fc03a802500fe028403380bb063a19b404281a926d632ac02c87d902861efca1a809702b2533c0ba409786b214f40eb40858cda04cc0428359043102162a481fa80ff01fc01a403f803a01d4042803f00fe02f41098545042d00fe04282090a6600fc109408580ce08bc01580a306f2526418e89251122225c04387b50eae08cc5fa401d80ea025c00e80851841025e04b801d0c1201f204bc01d03c602162a4807d8016047200ec075098a049c00e807d004a08340429545022502160d484c502c6057c7e490d9097612dc28c90c121aa047420395e705564f1203ec075098a04941c4807d01a6467203ec09700ea049431784c5003a10b49e296b7080a021403e8b6518960e9c7499390812f01d408e89a70c12312a042c075098a007401589a7278a5adc202807d074e) (q (ReplayFast.packedGroup 5 0x12c001802b0a560014153801c800b00dc026919c8007000c00280148007002400a82730006009c00381ad02d652cc02a4007802a002417740058202000400d80148007005400280030356005400c80110af5001600a80010356000c0248005000e006c2bd40058002012400a800100160262001c0150002139427b80030142012400684d700ba07fc37a887b0ea60afc0de854d0025000e00a800300160042001c015035604d409d81410b1600dc6ba826f10fd0006004800505a6003419980030002003c00b827f0612011401b805100ba00ac0638f1b007644f200bc2d3001a0ccc00b801f24421fc200fc00d066605a4487845e802f0054004800f00020014169800d0666000c00b81ad059209fc0dd804303de01ac7ed82ad015e008c1e240179ada003e000800505a600341998003001e00540c78037035a08f400b8f931ec2064c7a58f95121e01ac79f84b71f21005e0c7801727a603bc1ab816b032e00cc004907b1e1e41dc83e80bf086a0a14b114017832e04a2007c001000a0b4c0068333008a003c1de80e4801f00540fa857880030024002800300020c6c00a8009001e000c00280010376002c169800d0666521c154802b01ea0c0c00b81ad2c0a01ac00f802109b600fa00bc07b121e05c2007c01500020014169800d066657ac2bc800f029a48bc040400f801200141698333000609940e180388003003c00282d3002e4d4c1698005001e005c0068333001200540659487011e4a941418313003e093401580f5004201ec0238241009a101c00085768043243c9e98170802f00540068333004202b408c805f035a01ac0b780c1121e013400b4021801a0ccc00a809d077a573c2bc400f801200141698003060e08f40074017ae6e3f5a007c6270c3a189400b804d001a1a12002c0150012001413982d3066600340128021011201740b28009002a002c12a9351001e5d12012d5eb077a1a740048015001609cc015852b0095008600280210012005412a935101fd008600a800900160014139802b04aa0b4c006833300960a2c9a89745015601142958262800b002400a8021000a09cc015825505a600341998037031e09fca4380af00c2047c011830f01d1008600a8009000a09cc10d82d3001a0ccc00181ab0aea15c412080370592017415781e7055a008450a890f145e3f6a010c00305a6581414480210171001600a82d3001a0ccc002857500be5814034801f27a50016169800d066601ec4878d6d031d000e00a82d30006009402c8004804b00540018029000e487a001c02900060054003804a8007005400483290b8a0b4c00186cd128600bc43d88790056) (ReplayFast.packedGroup 0 0x150016000400a80030022006c02440038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38531 : (runProg 6 (evenMask 217) (s38531,get4 s38531 0) p38531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h47 h58 h64 h78 h87 h91 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38531 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,Z7180,(R u1 Z6 1)⟩,⟨(R u4 Z978 4),Z4656,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5523,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6146,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3862,(R (R Z7361 u30 30) u64 64),(R u1 Z181 1)⟩,⟨(R u87 Z1164 87),Z5103,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2068,Z5674,Z2068,Z2068⟩,⟨Z2896,Z6462,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z472 78),Z4298,(R (R Z7629 u64 64) u110 110),(R u78 Z472 78)⟩,⟨Z1346,(R Z5319 u91 91),Z1346,Z1346⟩,⟨(R Z2293 u124 124),Z5789,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6698 u64 64) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4483,(R (R Z7753 u30 30) u64 64),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1566,(R (R Z5420 u91 91) u103 103),Z1566,Z1566⟩,⟨Z2507,Z5856,Z2507,Z2507⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,Z7233,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z4690,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z5541 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R Z6230 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3884,Z7436,(R u78 Z268 78)⟩,⟨(R u32 Z1200 32),(R Z5135 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),Z5691,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6515,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4337 u91 91),(R Z7659 u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1399 32),Z5339,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u42 Z2354 42),Z5806,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3207 u110 110),(R Z6835 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4512,(R Z7807 u64 64),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1680,(R Z5450 u91 91),Z1680,Z1680⟩,⟨Z2600,(R Z5872 u124 124),Z2600,Z2600⟩,⟨Z3528,(R Z7005 u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,Z7260,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4722 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,Z5566,Z1950,Z1950⟩,⟨(R u117 Z2780 117),(R Z6310 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4154,(R Z7467 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1253 57),Z5163,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5717 u103 103),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z2945 121),(R Z6550 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4364 u91 91),(R (R Z7696 u30 30) u64 64),(R u68 Z592 68)⟩,⟨(R Z1469 u30 30),(R Z5372 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2412 47),Z5823,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3304,(R Z6897 u110 110),Z3304,Z3304⟩⟩,⟨⟨(R u65 Z851 65),(R Z4551 u103 103),(R (R Z7851 u64 64) u110 110),(R u65 Z851 65)⟩,⟨Z1761,(R Z5477 u91 91),Z1761,Z1761⟩,⟨Z2662,Z6006,Z2662,Z2662⟩,⟨Z3579,(R Z7052 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,Z7296,(R u68 Z162 68)⟩,⟨Z1116,Z5084,Z1116,Z1116⟩,⟨(R u47 Z1985 47),Z5582,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2820 53),Z6382,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4188,Z7514,(R u1 Z398 1)⟩,⟨Z1316,Z5181,Z1316,Z1316⟩,⟨(R Z2240 u111 111),(R Z5736 u103 103),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3024,(R Z6626 u64 64),Z3024,Z3024⟩⟩,⟨⟨(R u78 Z683 78),Z4406,(R Z7722 u64 64),(R u78 Z683 78)⟩,⟨(R u78 Z1534 78),(R Z5400 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u47 Z2461 47),Z5839,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3355,Z6921,Z3355,Z3355⟩⟩,⟨⟨Z915,Z4628,Z915,Z915⟩,⟨Z1815,(R Z5494 u91 91),Z1815,Z1815⟩,⟨Z2690,Z6078,Z2690,Z2690⟩,⟨Z3620,(R Z7128 u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z7190,(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z4668,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5527,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2734 53),(R Z6166 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R Z7369 u64 64),(R u65 Z206 65)⟩,⟨(R u87 Z1172 87),Z5108,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2076,Z5678,Z2076,Z2076⟩,⟨Z2902,Z6486,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z499 15),Z4310,(R Z7639 u110 110),(R u15 Z499 15)⟩,⟨Z1355,(R Z5323 u91 91),Z1355,Z1355⟩,⟨(R u47 Z2299 47),Z5794,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3158,Z6740,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z713 15),Z4492,(R (R Z7759 u30 30) u110 110),(R u15 Z713 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5425 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5860 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z6983,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7238 u30 30),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),Z4704,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1917 117),Z5554,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),(R Z6253 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4125,(R Z7443 u64 64),(R u15 Z290 15)⟩,⟨(R u87 Z1211 87),(R Z5140 u103 103),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u42 Z2137 42),(R Z5695 u124 124),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2930 121),Z6525,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4342 u91 91),(R Z7672 u64 64),(R u4 Z563 4)⟩,⟨(R u32 Z1407 32),Z5356,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2362,(R Z5811 u124 124),Z2362,Z2362⟩,⟨(R u47 Z3231 47),Z6848,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4523 u103 103),(R Z7817 u64 64),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1698 65),(R (R Z5456 u91 91) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z5962,Z2608,Z2608⟩,⟨Z3546,(R Z7021 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,(R Z7268 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R Z4727 u124 124),Z1079,Z1079⟩,⟨Z1963,Z5570,Z1963,Z1963⟩,⟨(R u117 Z2784 117),Z6326,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4165,Z7474,(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5167,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,(R (R Z5722 u103 103) u124 124),Z2193,Z2193⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6562 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z618,(R Z4368 u91 91),(R Z7701 u110 110),Z618⟩,⟨Z1473,(R Z5387 u124 124),Z1473,Z1473⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5827,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R (R Z3315 u96 96) u124 124),Z6905,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z882,Z4596,Z882,Z882⟩,⟨Z1765,(R Z5481 u91 91),Z1765,Z1765⟩,⟨Z2668,Z6030,Z2668,Z2668⟩,⟨Z3591,(R Z7081 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R Z7306 u64 64),(R u68 Z166 68)⟩,⟨Z1123,(R Z5088 u91 91),Z1123,Z1123⟩,⟨Z2030,Z5586,Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R Z6398 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4260,(R (R Z7527 u30 30) u110 110),(R u65 Z421 65)⟩,⟨Z1328,Z5185,Z1328,Z1328⟩,⟨(R u42 Z2245 42),(R (R Z5740 u103 103) u124 124),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3060,Z6646,Z3060,Z3060⟩⟩,⟨⟨(R u78 Z690 78),(R Z4411 u124 124),(R (R Z7729 u64 64) u110 110),(R u78 Z690 78)⟩,⟨Z1544,(R Z5405 u124 124),Z1544,Z1544⟩,⟨Z2469,Z5843,Z2469,Z2469⟩,⟨Z3373,(R Z6928 u110 110),Z3373,Z3373⟩⟩,⟨⟨Z932,Z4635,Z932,Z932⟩,⟨(R u4 Z1822 4),(R Z5498 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u124 124),(R Z6098 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3642,(R (R Z7136 u30 30) u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7194,(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4674,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R Z6193 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,Z7406,(R u65 Z218 65)⟩,⟨(R u87 Z1178 87),(R Z5112 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2080 u103 103),Z5682,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2906,(R Z6495 u30 30),Z2906,Z2906⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4316 u91 91),(R Z7646 u30 30),(R (R Z540 u79 79) u91 91)⟩,⟨Z1362,Z5328,Z1362,Z1362⟩,⟨(R (R Z2344 u110 110) u111 111),Z5798,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6785,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4502 u124 124),(R (R Z7768 u30 30) u64 64),(R u15 Z717 15)⟩,⟨(R u32 Z1623 32),(R Z5429 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5864,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,Z6987,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3764,Z7243,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1044 u23 23),(R Z4712 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1935,Z5558,Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6274,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,(R Z4130 u91 91),(R (R Z7449 u30 30) u110 110),Z334⟩,⟨Z1224,(R (R Z5145 u103 103) u124 124),Z1224,Z1224⟩,⟨(R u42 Z2143 42),(R Z5699 u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2934 121),(R Z6531 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4350 u91 91),(R (R Z7684 u64 64) u110 110),(R u68 Z577 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5362,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2404 47),(R Z5815 u124 124),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3258 u111 111),(R Z6874 u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4536 u103 103),Z7825,(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5460 u91 91) u103 103),Z1712,Z1712⟩,⟨Z2613,Z5978,Z2613,Z2613⟩,⟨Z3563,(R Z7027 u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3801,(R Z7279 u110 110),(R u4 Z145 4)⟩,⟨(R Z1100 u30 30),Z4731,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,(R Z5574 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2788 117),(R Z6346 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4174,(R Z7479 u110 110),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),Z5171,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2207 47),(R Z5726 u103 103),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3002 57),Z6570,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4386,Z7707,(R u78 Z633 78)⟩,⟨Z1487,Z5391,Z1487,Z1487⟩,⟨(R u47 (R u15 Z2420 15) 47),Z5831,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩,⟨⟨Z895,(R Z4610 u124 124),Z895,Z895⟩,⟨Z1787,(R (R Z5485 u91 91) u124 124),Z1787,Z1787⟩,⟨Z2677,Z6046,Z2677,Z2677⟩,⟨Z3596,(R Z7108 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R Z7342 u64 64),(R u68 Z170 68)⟩,⟨Z1127,(R Z5094 u91 91),Z1127,Z1127⟩,⟨Z2042,(R Z5657 u103 103),Z2042,Z2042⟩,⟨Z2869,Z6422,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z428 65),Z4278,(R Z7560 u64 64),(R u65 Z428 65)⟩,⟨Z1333,Z5189,Z1333,Z1333⟩,⟨(R u42 Z2258 42),(R Z5745 u103 103),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z6670 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4417,(R (R Z7737 u30 30) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨Z2498,(R Z5847 u124 124),Z2498,Z2498⟩,⟨Z3382,(R Z6936 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R Z942 u23 23),Z4642,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1831 4),(R Z5502 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),Z6114,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3651,(R Z7162 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7200,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z4682 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5537 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z6213,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z7430 u110 110),(R Z250 u14 14)⟩,⟨Z1182,Z5129,Z1182,Z1182⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5686,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2910,Z6502,Z2910,Z2910⟩⟩,⟨⟨Z546,(R (R Z4328 u91 91) u103 103),(R (R Z7651 u30 30) u64 64),Z546⟩,⟨Z1367,Z5333,Z1367,Z1367⟩,⟨(R u42 Z2349 42),Z5802,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3197,(R Z6828 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4508,(R Z7787 u110 110),(R u47 (R u15 Z721 15) 47)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5446 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2581 u58 58),Z5868,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3505,(R (R Z6997 u30 30) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R Z7250 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z4717,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,Z5562,Z1945,Z1945⟩,⟨(R u53 Z2760 53),Z6298,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4136,Z7459,(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z5158,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2151 42),Z5704,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2939 121),(R Z6541 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4358 u91 91) u124 124),(R Z7691 u30 30),(R u68 Z586 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5367 u103 103),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5819,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R Z3263 u111 111),Z6884,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z833,(R Z4540 u103 103),(R Z7833 u110 110),Z833⟩,⟨Z1735,(R Z5473 u91 91),Z1735,Z1735⟩,⟨Z2635,(R Z5989 u30 30),Z2635,Z2635⟩,⟨Z3570,Z7037,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3809,(R Z7286 u64 64),(R u4 Z154 4)⟩,⟨Z1108,(R Z5077 u103 103),Z1108,Z1108⟩,⟨(R u47 Z1979 47),(R Z5578 u124 124),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u53 Z2808 53),(R Z6362 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4184,(R (R Z7485 u64 64) u110 110),(R u68 Z379 68)⟩,⟨Z1302,Z5176,Z1302,Z1302⟩,⟨(R Z2236 u111 111),(R Z5730 u103 103),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3012 57),Z6606,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4394,Z7712,(R Z651 u79 79)⟩,⟨Z1499,Z5395,Z1499,Z1499⟩,⟨(R u47 Z2455 47),(R Z5835 u124 124),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨Z1799,(R Z5490 u91 91),Z1799,Z1799⟩,⟨Z2681,(R Z6061 u30 30),Z2681,Z2681⟩,⟨Z3616,Z7120,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3858,Z7348,(R u68 Z174 68)⟩,⟨(R u87 Z1160 87),(R Z5098 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2053,(R Z5661 u103 103),Z2053,Z2053⟩,⟨(R Z2883 u64 64),(R Z6446 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,Z4283,(R Z7595 u30 30),Z440⟩,⟨Z1338,(R Z5313 u91 91),Z1338,Z1338⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5749 u103 103),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6685 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4470 u103 103),(R (R Z7744 u30 30) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5415 u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R Z2502 u110 110) u111 111),Z5852,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3417,Z6941,Z3417,Z3417⟩⟩,⟨⟨(R Z967 u91 91),Z4646,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5506 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),(R Z6129 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3677,Z7173,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,Z7183,(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z4662 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5524,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6150,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3863,Z7362,(R u1 Z182 1)⟩,⟨(R u87 Z1165 87),(R Z5104 u103 103),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2070,Z5675,Z2070,Z2070⟩,⟨Z2899,Z6470,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z478 78),(R Z4302 u124 124),(R Z7633 u30 30),(R u78 Z478 78)⟩,⟨Z1348,(R Z5320 u91 91),Z1348,Z1348⟩,⟨(R (R Z2294 u106 106) u124 124),Z5791,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4484,(R Z7754 u30 30),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),(R Z5422 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5857 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3477,(R Z6970 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7234 u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z4692,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z5551,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z6234,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3886,Z7438,(R u78 Z269 78)⟩,⟨(R u32 Z1202 32),Z5136,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),Z5692,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z6517 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4338 u91 91),Z7662,(R u4 Z557 4)⟩,⟨(R u32 Z1400 32),(R Z5352 u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2356,Z5807,Z2356,Z2356⟩,⟨(R Z3208 u110 110),(R Z6838 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z758,(R Z4519 u103 103),(R Z7808 u110 110),Z758⟩,⟨(R u65 Z1689 65),(R (R Z5451 u91 91) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,(R Z5914 u30 30),Z2601,Z2601⟩,⟨Z3530,(R Z7008 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R Z7261 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4724 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,Z5567,Z1951,Z1951⟩,⟨(R u117 Z2781 117),Z6314,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4156,(R Z7470 u110 110),(R u4 Z352 4)⟩,⟨(R u57 Z1254 57),Z5164,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z5718 u103 103),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z2977 121),(R (R Z6553 u30 30) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,(R Z4365 u91 91),Z7697,Z599⟩,⟨(R Z1470 u30 30),Z5382,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2413 47),Z5824,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z6900 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z859,(R Z4552 u103 103),Z859,Z859⟩,⟨(R Z1762 u106 106),(R (R Z5478 u91 91) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z6010,Z2665,Z2665⟩,⟨Z3581,Z7053,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,Z7298,(R u68 Z163 68)⟩,⟨Z1117,(R Z5085 u124 124),Z1117,Z1117⟩,⟨(R u47 Z1986 47),Z5583,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2833 117),Z6383,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4254 u91 91),(R Z7518 u110 110),(R u1 Z404 1)⟩,⟨Z1317,Z5182,Z1317,Z1317⟩,⟨(R Z2241 u111 111),(R Z5737 u103 103),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3036 121),Z6630,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4408,(R Z7723 u110 110),(R u78 Z684 78)⟩,⟨Z1535,Z5401,Z1535,Z1535⟩,⟨(R u47 Z2463 47),(R Z5840 u124 124),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3357,Z6923,Z3357,Z3357⟩⟩,⟨⟨Z916,Z4632,Z916,Z916⟩,⟨(R Z1816 u103 103),(R Z5495 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2693,Z6082,Z2693,Z2693⟩,⟨Z3629,(R Z7129 u30 30),Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z7191,(R u1 Z14 1)⟩,⟨(R u4 Z987 4),Z4670,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5528,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6174,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3873,(R Z7387 u64 64),(R u65 Z208 65)⟩,⟨(R u87 Z1175 87),Z5109,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2077 u103 103),Z5679,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2903,(R Z6490 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u15 Z505 15),Z4312,Z7641,(R u15 Z505 15)⟩,⟨Z1358,(R (R Z5324 u91 91) u124 124),Z1358,Z1358⟩,⟨Z2320,Z5795,Z2320,Z2320⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z6747 u64 64),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4496,(R (R Z7762 u30 30) u64 64),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u32 Z1611 32),(R Z5426 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5861 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,Z6984,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,Z7239,(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4705,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1919 u103 103),Z5555,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2753,Z6262,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z296 15),Z4126,(R Z7444 u30 30),(R u15 Z296 15)⟩,⟨(R u87 Z1212 87),(R Z5141 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2138 42),Z5696,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2931 121),Z6526,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4344 u91 91),(R Z7677 u64 64),(R u4 Z564 4)⟩,⟨(R u32 Z1412 32),Z5359,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u42 Z2365 42),Z5812,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3233 u64 64),Z6858,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4524 u103 103),(R Z7819 u110 110),(R u78 Z797 78)⟩,⟨(R u65 Z1700 65),(R (R Z5457 u91 91) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z5966,Z2609,Z2609⟩,⟨Z3547,(R Z7023 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3797,(R Z7271 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R Z4728 u124 124),Z1082,Z1082⟩,⟨Z1966,Z5571,Z1966,Z1966⟩,⟨(R u117 Z2785 117),Z6330,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4166,(R Z7475 u110 110),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5168,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2194 47),(R Z5723 u103 103),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2999,(R (R Z6565 u30 30) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z619,Z4374,Z7703,Z619⟩,⟨Z1474,Z5388,Z1474,Z1474⟩,⟨(R u47 (R u15 Z2417 15) 47),Z5828,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6906,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z885,Z4600,Z885,Z885⟩,⟨Z1771,(R Z5482 u91 91),Z1771,Z1771⟩,⟨Z2669,Z6034,Z2669,Z2669⟩,⟨Z3593,Z7084,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,Z7332,(R u68 Z167 68)⟩,⟨Z1124,(R Z5090 u91 91),Z1124,Z1124⟩,⟨Z2032,(R Z5654 u103 103),Z2032,Z2032⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6409 u30 30),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4266,(R (R Z7530 u30 30) u64 64),(R u65 Z422 65)⟩,⟨Z1329,Z5186,Z1329,Z1329⟩,⟨Z2248,(R Z5741 u103 103),Z2248,Z2248⟩,⟨Z3061,Z6654,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z692 78),(R Z4412 u124 124),(R Z7732 u64 64),(R u78 Z692 78)⟩,⟨(R u78 Z1545 78),Z5406,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2472,(R Z5844 u124 124),Z2472,Z2472⟩,⟨Z3375,(R Z6931 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z938 u23 23),Z4636,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1825 4),(R Z5499 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u124 124),Z6102,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3645,(R Z7151 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7196,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z4676,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z5534 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),(R Z6194 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R Z7422 u64 64),(R u65 Z219 65)⟩,⟨(R u87 Z1179 87),Z5113,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2081 u103 103),Z5683,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2907,Z6497,Z2907,Z2907⟩⟩,⟨⟨(R Z543 u91 91),(R Z4322 u91 91),(R Z7647 u30 30),(R Z543 u91 91)⟩,⟨Z1363,(R Z5329 u103 103),Z1363,Z1363⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5799 u124 124),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R (R Z3183 u30 30) u58 58),Z6787,(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4503 u124 124),Z7774,(R u47 (R u15 Z718 15) 47)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5430 u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2560,Z5865,Z2560,Z2560⟩,⟨Z3500,(R Z6988 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R Z7244 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4714,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1937,Z5559,Z1937,Z1937⟩,⟨(R u53 Z2757 53),(R Z6278 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4132 u91 91),(R (R Z7452 u30 30) u64 64),(R u4 Z335 4)⟩,⟨(R Z1234 u96 96),(R Z5146 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u42 Z2145 42),Z5701,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2936 121),(R Z6534 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4352 u91 91),(R Z7687 u64 64),(R u68 Z580 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5364 u103 103),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5816,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3259,(R Z6877 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z817 1),(R Z4537 u103 103),(R Z7826 u64 64),(R u1 Z817 1)⟩,⟨(R u42 Z1720 42),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2622,Z5982,Z2622,Z2622⟩,⟨Z3564,(R Z7030 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3803,(R Z7282 u64 64),(R u4 Z149 4)⟩,⟨(R Z1101 u30 30),Z4732,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1974 u110 110),Z5575,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2789 117),Z6350,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4176,Z7481,(R u68 Z373 68)⟩,⟨Z1288,Z5172,Z1288,Z1288⟩,⟨Z2219,(R Z5727 u103 103),Z2219,Z2219⟩,⟨(R u57 Z3003 57),Z6581,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4388,(R Z7708 u110 110),(R u78 Z634 78)⟩,⟨Z1495,Z5392,Z1495,Z1495⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z5832 u124 124),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3331,Z6911,Z3331,Z3331⟩⟩,⟨⟨Z897,(R Z4612 u124 124),Z897,Z897⟩,⟨Z1788,(R Z5486 u91 91),Z1788,Z1788⟩,⟨Z2678,Z6050,Z2678,Z2678⟩,⟨Z3613,(R Z7117 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R Z7343 u30 30),(R u68 Z171 68)⟩,⟨Z1128,(R Z5095 u91 91),Z1128,Z1128⟩,⟨Z2044,(R Z5658 u103 103),Z2044,Z2044⟩,⟨Z2878,Z6426,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z4279,(R (R Z7563 u64 64) u110 110),(R u65 Z430 65)⟩,⟨Z1335,(R Z5190 u124 124),Z1335,Z1335⟩,⟨Z2267,(R Z5746 u103 103),Z2267,Z2267⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z6673 u110 110),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4418,(R (R Z7740 u30 30) u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1554 32),(R Z5412 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2499,Z5848,Z2499,Z2499⟩,⟨Z3384,Z6937,Z3384,Z3384⟩⟩,⟨⟨(R u87 Z944 87),Z4643,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1833 4),(R (R Z5503 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u124 124),Z6118,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3671,(R Z7166 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7201 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z4684 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1887 53),(R Z5538 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2744 117),Z6214,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3881,(R Z7433 u64 64),(R Z254 u14 14)⟩,⟨(R u32 Z1193 32),Z5130,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5687,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2911,Z6510,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z548 4),(R Z4334 u91 91),Z7654,(R u4 Z548 4)⟩,⟨Z1394,Z5336,Z1394,Z1394⟩,⟨Z2350,Z5803,Z2350,Z2350⟩,⟨Z3199,(R Z6829 u30 30),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z722 15),Z4509,(R Z7790 u64 64),(R u15 Z722 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5447 u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2582 u58 58),(R Z5869 u124 124),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3517,(R (R Z7000 u30 30) u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R Z7252 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4718,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1947,(R Z5563 u124 124),Z1947,Z1947⟩,⟨(R u53 Z2761 53),Z6302,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4142,(R Z7460 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),Z5160,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2154 42),(R Z5705 u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2942 121),(R Z6545 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4359 u91 91) u124 124),(R Z7692 u30 30),(R u68 Z587 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5369 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u47 Z2409 47),(R Z5820 u124 124),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3292,Z6885,Z3292,Z3292⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4542 u103 103) u124 124),(R Z7836 u64 64),(R u65 Z840 65)⟩,⟨Z1744,(R Z5474 u91 91),Z1744,Z1744⟩,⟨Z2648,Z5994,Z2648,Z2648⟩,⟨Z3572,Z7038,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R (R Z7289 u64 64) u110 110),(R u4 Z158 4)⟩,⟨Z1113,Z5079,Z1113,Z1113⟩,⟨Z1981,Z5579,Z1981,Z1981⟩,⟨(R u53 Z2809 53),Z6370,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,Z4185,(R Z7488 u64 64),Z387⟩,⟨(R (R Z1310 u30 30) u58 58),Z5177,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2237 u111 111),(R Z5731 u103 103),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),Z6610,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4396,Z7713,(R u78 Z679 78)⟩,⟨Z1531,Z5396,Z1531,Z1531⟩,⟨(R u47 Z2456 47),(R Z5836 u124 124),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3351,(R Z6916 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z911,Z4622,Z911,Z911⟩,⟨Z1805,(R (R Z5491 u91 91) u124 124),Z1805,Z1805⟩,⟨Z2683,Z6066,Z2683,Z2683⟩,⟨Z3617,Z7123,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z175,Z3859,(R Z7349 u110 110),Z175⟩,⟨(R u87 Z1161 87),(R (R Z5099 u91 91) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2055,(R Z5662 u103 103),Z2055,Z2055⟩,⟨(R Z2885 u64 64),Z6450,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u42 Z450 42),Z4290,(R (R Z7596 u30 30) u64 64),(R u42 Z450 42)⟩,⟨Z1339,(R Z5315 u91 91),Z1339,Z1339⟩,⟨(R Z2290 u106 106),(R (R Z5750 u103 103) u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4472 u103 103),(R (R Z7747 u30 30) u64 64),(R u15 Z706 15)⟩,⟨(R u32 Z1560 32),(R Z5416 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2503 u110 110) u111 111),Z5853,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3418,(R Z6942 u110 110),Z3418,Z3418⟩⟩,⟨⟨Z970,Z4647,Z970,Z970⟩,⟨(R u4 Z1838 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z6130 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,Z7176,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R Z7184 u110 110),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R Z4664 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z5525,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z6154 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3864,Z7365,(R u1 Z186 1)⟩,⟨(R u87 Z1166 87),Z5106,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2071,Z5676,Z2071,Z2071⟩,⟨Z2900,Z6474,Z2900,Z2900⟩⟩,⟨⟨(R Z490 u106 106),Z4306,Z7635,(R Z490 u106 106)⟩,⟨Z1349,(R Z5321 u91 91),Z1349,Z1349⟩,⟨Z2295,Z5792,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6719,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4488,(R (R Z7755 u30 30) u110 110),(R u15 Z711 15)⟩,⟨(R u15 Z1572 15),(R Z5423 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5858,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3481,(R Z6981 u64 64),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,Z7236,(R u65 Z31 65)⟩,⟨Z1018,Z4696,Z1018,Z1018⟩,⟨(R u117 Z1907 117),Z5552,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6238,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z3931 u103 103),Z7439,(R u78 Z274 78)⟩,⟨(R Z1205 u23 23),Z5137,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z6518 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4339 u91 91),(R Z7663 u110 110),(R u4 Z560 4)⟩,⟨(R u32 Z1401 32),Z5354,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u42 Z2359 42),(R Z5808 u124 124),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3209 u110 110),(R (R Z6844 u30 30) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4520 u103 103),(R Z7811 u64 64),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u65 Z1692 65),(R Z5452 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z5923,Z2602,Z2602⟩,⟨Z3531,(R Z7015 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R Z7264 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z4725 u124 124),Z1076,Z1076⟩,⟨Z1954,Z5568,Z1954,Z1954⟩,⟨(R u117 Z2782 117),Z6318,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4158,Z7472,(R u4 Z353 4)⟩,⟨Z1256,Z5165,Z1256,Z1256⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z5719 u103 103),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 Z2979 121),(R (R Z6554 u30 30) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4366 u91 91),Z7699,(R u15 Z613 15)⟩,⟨(R Z1471 u30 30),Z5383,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5825 u124 124),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R (R Z3313 u96 96) u124 124),Z6901,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z864,Z4592,Z864,Z864⟩,⟨(R Z1763 u106 106),(R Z5479 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R Z6014 u110 110),Z2666,Z2666⟩,⟨Z3585,Z7057,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,Z7299,(R u68 Z164 68)⟩,⟨Z1119,Z5086,Z1119,Z1119⟩,⟨Z1987,(R Z5584 u124 124),Z1987,Z1987⟩,⟨(R u117 Z2834 117),(R Z6386 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4256 u91 91),(R Z7521 u64 64),(R u65 Z415 65)⟩,⟨Z1325,Z5183,Z1325,Z1325⟩,⟨Z2242,(R Z5738 u103 103),Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z6634,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4409 u124 124),(R Z7726 u64 64),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),Z5402,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2465,Z5841,Z2465,Z2465⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩,⟨⟨Z917,Z4633,Z917,Z917⟩,⟨(R Z1817 u103 103),(R (R Z5496 u91 91) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2704,(R Z6086 u110 110),Z2704,Z2704⟩,⟨Z3635,(R Z7132 u30 30),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R Z7192 u30 30),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z4671,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z5529 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6185,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3874,(R (R Z7394 u64 64) u110 110),(R u65 Z212 65)⟩,⟨(R u87 Z1176 87),Z5110,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2078 u103 103),Z5680,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2904,(R Z6493 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z512 15),(R Z4314 u91 91),(R Z7642 u64 64),(R u15 Z512 15)⟩,⟨Z1359,(R Z5325 u91 91),Z1359,Z1359⟩,⟨Z2339,Z5796,Z2339,Z2339⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),Z6755,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4498,(R (R Z7764 u30 30) u110 110),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u32 Z1612 32),(R Z5427 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5862,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,Z6985,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7240,Z35⟩,⟨(R u53 Z1041 53),Z4707,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,(R Z5556 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z6266,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z304 u23 23),Z4127,(R Z7447 u30 30),(R Z304 u23 23)⟩,⟨(R u87 Z1215 87),(R Z5142 u103 103),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u42 Z2140 42),Z5697,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2932 121),(R Z6529 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4346 u91 91),(R Z7678 u110 110),(R u4 Z566 4)⟩,⟨(R u32 Z1413 32),(R Z5360 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2402 47),Z5813,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3244,(R Z6862 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z799 78),(R Z4528 u103 103),Z7821,(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),(R (R Z5458 u91 91) u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z5970,Z2610,Z2610⟩,⟨Z3550,Z7025,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R Z7274 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z4729,Z1088,Z1088⟩,⟨(R Z1971 u110 110),Z5572,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2786 117),(R Z6334 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4170,Z7477,(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R Z5169 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2196 47),(R Z5724 u103 103),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3000 57),(R (R Z6566 u30 30) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4376,(R Z7704 u64 64),(R u78 Z631 78)⟩,⟨Z1476,Z5389,Z1476,Z1476⟩,⟨(R u47 Z2418 47),(R Z5829 u124 124),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3317,(R Z6907 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z887,Z4604,Z887,Z887⟩,⟨Z1777,(R Z5483 u91 91),Z1777,Z1777⟩,⟨Z2671,Z6038,Z2671,Z2671⟩,⟨Z3594,(R Z7085 u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R Z7333 u30 30),(R u68 Z168 68)⟩,⟨Z1125,(R (R Z5091 u91 91) u103 103),Z1125,Z1125⟩,⟨Z2033,(R Z5655 u103 103),Z2033,Z2033⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6410 u30 30),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4270 u103 103),Z7541,(R u65 Z424 65)⟩,⟨Z1330,(R Z5187 u124 124),Z1330,Z1330⟩,⟨(R u42 Z2254 42),(R Z5742 u103 103),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3062,(R Z6658 u110 110),Z3062,Z3062⟩⟩,⟨⟨(R u78 Z695 78),Z4414,(R Z7735 u30 30),(R u78 Z695 78)⟩,⟨(R u78 Z1546 78),Z5407,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2480 u64 64),Z5845,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩,⟨⟨(R Z940 u23 23),(R Z4638 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1827 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z6106,Z2715,Z2715⟩,⟨Z3647,(R Z7157 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,Z7197,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z4678,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z5535 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6202,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3878,(R Z7424 u30 30),Z228⟩,⟨(R u87 Z1180 87),Z5114,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2082,(R Z5684 u124 124),Z2082,Z2082⟩,⟨Z2908,Z6498,Z2908,Z2908⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4324 u91 91),(R (R Z7648 u30 30) u110 110),(R (R Z544 u79 79) u91 91)⟩,⟨Z1364,Z5331,Z1364,Z1364⟩,⟨(R Z2346 u110 110),Z5800,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z6789 u110 110),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4504 u124 124),Z7776,(R u15 Z719 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5443 u91 91) u103 103),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2573,(R Z5866 u124 124),Z2573,Z2573⟩,⟨Z3501,(R Z6991 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R Z7247 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z4715,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,Z5560,Z1939,Z1939⟩,⟨(R u53 Z2758 53),Z6286,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4133,Z7455,(R u4 Z339 4)⟩,⟨Z1235,(R Z5147 u103 103),Z1235,Z1235⟩,⟨(R u42 Z2147 42),(R Z5702 u124 124),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2937 121),(R Z6537 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4354 u91 91),(R Z7688 u30 30),(R u68 Z581 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5365 u103 103),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2406 47),Z5817,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3260 u111 111),(R (R Z6880 u64 64) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4538 u103 103),(R (R Z7829 u64 64) u110 110),(R u1 Z819 1)⟩,⟨(R u42 Z1726 42),(R (R Z5462 u91 91) u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2623,Z5985,Z2623,Z2623⟩,⟨Z3566,(R (R Z7033 u64 64) u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3806,(R Z7283 u110 110),(R u4 Z152 4)⟩,⟨Z1103,(R Z5073 u91 91),Z1103,Z1103⟩,⟨(R Z1975 u110 110),Z5576,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,Z6358,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R Z4178 u124 124),(R Z7482 u64 64),(R u68 Z377 68)⟩,⟨Z1291,Z5174,Z1291,Z1291⟩,⟨Z2224,(R Z5728 u103 103),Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z6594,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4392,Z7710,(R u78 Z635 78)⟩,⟨Z1497,Z5393,Z1497,Z1497⟩,⟨(R u47 Z2422 47),Z5833,(R u47 Z2422 47),(R u47 Z2422 47)⟩,⟨Z3337,Z6912,Z3337,Z3337⟩⟩,⟨⟨Z899,Z4616,Z899,Z899⟩,⟨Z1789,(R Z5487 u91 91),Z1789,Z1789⟩,⟨Z2679,Z6054,Z2679,Z2679⟩,⟨Z3614,(R Z7118 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,Z7344,(R u68 Z172 68)⟩,⟨(R u87 Z1156 87),(R Z5096 u91 91),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2046,(R Z5659 u103 103),Z2046,Z2046⟩,⟨(R Z2880 u64 64),Z6430,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4281,(R Z7566 u64 64),(R u65 Z431 65)⟩,⟨Z1336,(R Z5191 u124 124),Z1336,Z1336⟩,⟨Z2273,(R (R Z5747 u103 103) u124 124),Z2273,Z2273⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z6674 u110 110),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4419,(R Z7742 u30 30),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5413,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2500,(R Z5850 u124 124),Z2500,Z2500⟩,⟨Z3412,Z6938,Z3412,Z3412⟩⟩,⟨⟨(R u87 Z950 87),Z4644,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1834 4),(R Z5504 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6122,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,(R (R Z7169 u64 64) u110 110),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7226 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z4686,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),(R (R Z5539 u103 103) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),(R Z6218 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3882,(R Z7434 u30 30),(R u78 Z262 78)⟩,⟨(R u32 Z1196 32),Z5131,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2095 57),Z5689,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z6513,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4335 u91 91),(R Z7656 u110 110),(R u4 Z551 4)⟩,⟨(R u32 Z1395 32),(R Z5337 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2351,(R Z5804 u124 124),Z2351,Z2351⟩,⟨(R Z3205 u110 110),Z6831,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4510,(R (R Z7793 u64 64) u110 110),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1659,(R Z5448 u91 91),Z1659,Z1659⟩,⟨(R Z2585 u58 58),(R Z5870 u124 124),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3521,Z7002,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3783,(R (R Z7256 u30 30) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4719,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1948,Z5564,Z1948,Z1948⟩,⟨(R u53 Z2762 53),Z6306,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4146 u103 103),Z7462,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5161,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z5706 u124 124),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 Z2943 121),(R Z6546 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4360 u91 91) u124 124),(R (R Z7693 u30 30) u110 110),(R u68 Z589 68)⟩,⟨Z1447,(R (R Z5370 u103 103) u124 124),Z1447,Z1447⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5821,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3293,Z6886,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4544 u103 103) u124 124),(R (R Z7839 u64 64) u110 110),(R u65 Z843 65)⟩,⟨Z1750,(R Z5475 u91 91),Z1750,Z1750⟩,⟨Z2660,Z5998,Z2660,Z2660⟩,⟨Z3574,Z7044,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R Z7292 u64 64),(R u68 Z160 68)⟩,⟨Z1114,Z5080,Z1114,Z1114⟩,⟨(R u47 Z1982 47),Z5580,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2817 53),Z6374,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R Z7502 u30 30),(R u1 Z389 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5179,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2238 u111 111),(R Z5732 u103 103),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3014 57),(R Z6614 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4398,Z7718,(R u78 Z680 78)⟩,⟨(R u78 Z1532 78),Z5397,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u47 Z2458 47),Z5837,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩,⟨⟨Z913,Z4624,Z913,Z913⟩,⟨(R Z1813 u103 103),(R Z5492 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2684,Z6070,Z2684,Z2684⟩,⟨Z3618,(R Z7124 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3860,Z7351,(R u1 Z176 1)⟩,⟨(R u87 Z1162 87),(R Z5100 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2056,Z5672,Z2056,Z2056⟩,⟨Z2893,(R Z6453 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u42 Z456 42),Z4294,(R Z7608 u110 110),(R u42 Z456 42)⟩,⟨Z1340,(R (R Z5316 u91 91) u103 103),Z1340,Z1340⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5751 u103 103) u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6694 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4480,(R Z7749 u30 30),(R u15 Z707 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5417,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z5854 u124 124),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3420,Z6944,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z973 4),Z4648,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5508 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6138,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3690,Z7177,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R Z7187 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z4666,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5526,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6162,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R Z7366 u110 110),(R u65 Z202 65)⟩,⟨(R u87 Z1169 87),Z5107,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2073,(R Z5677 u124 124),Z2073,Z2073⟩,⟨Z2901,(R Z6478 u110 110),Z2901,Z2901⟩⟩,⟨⟨Z493,Z4308,Z7637,Z493⟩,⟨Z1350,(R Z5322 u91 91),Z1350,Z1350⟩,⟨(R u47 Z2296 47),(R Z5793 u124 124),(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6737,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4490,(R (R Z7758 u30 30) u64 64),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u87 Z1594 87),(R Z5424 u91 91),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5859,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,(R Z6982 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7237 u64 64),(R u65 Z32 65)⟩,⟨Z1023,(R Z4700 u124 124),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5553,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z6246,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z277,Z3966,(R Z7440 u110 110),Z277⟩,⟨(R u87 Z1209 87),(R Z5139 u103 103),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u121 Z2128 121),Z5694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6519 u110 110),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4340 u91 91),(R Z7666 u64 64),(R u4 Z561 4)⟩,⟨(R u32 Z1406 32),Z5355,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u42 Z2360 42),Z5809,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3211,(R (R Z6847 u30 30) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4521 u103 103),(R (R Z7814 u64 64) u110 110),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1694 65),(R Z5453 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z5954,Z2607,Z2607⟩,⟨Z3534,(R Z7018 u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3793,Z7267,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,(R Z4726 u124 124),Z1077,Z1077⟩,⟨Z1957,(R Z5569 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2783 117),Z6322,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4164,(R Z7473 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5166,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z5721 u103 103),Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R Z6561 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4367 u91 91),Z7700,(R u15 Z615 15)⟩,⟨(R Z1472 u30 30),Z5386,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2415 47),Z5826,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3314 u96 96),Z6902,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z879,Z4594,Z879,Z879⟩,⟨(R Z1764 u106 106),(R Z5480 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z6022,Z2667,Z2667⟩,⟨Z3589,Z7059,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3832,(R Z7303 u110 110),(R u68 Z165 68)⟩,⟨Z1121,Z5087,Z1121,Z1121⟩,⟨(R u47 Z1995 47),(R Z5585 u124 124),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6394,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4258,(R Z7523 u30 30),(R u65 Z418 65)⟩,⟨Z1326,(R Z5184 u124 124),Z1326,Z1326⟩,⟨(R u42 Z2243 42),(R Z5739 u103 103),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3039 121),(R Z6638 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4410 u124 124),(R Z7728 u110 110),(R u78 Z689 78)⟩,⟨(R u78 Z1543 78),Z5404,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2467,Z5842,Z2467,Z2467⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩,⟨⟨Z926,Z4634,Z926,Z926⟩,⟨Z1818,(R Z5497 u91 91),Z1818,Z1818⟩,⟨Z2705,Z6094,Z2705,Z2705⟩,⟨Z3639,(R (R Z7133 u30 30) u110 110),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7193,(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z4672,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5530,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6190,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R Z7397 u64 64),(R u65 Z214 65)⟩,⟨(R u87 Z1177 87),Z5111,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2079 u103 103),Z5681,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2905,(R Z6494 u30 30),Z2905,Z2905⟩⟩,⟨⟨Z517,(R Z4315 u91 91),(R Z7643 u30 30),Z517⟩,⟨Z1361,(R Z5326 u91 91),Z1361,Z1361⟩,⟨(R (R Z2342 u110 110) u111 111),Z5797,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),Z6768,(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4500,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u15 Z716 15)⟩,⟨(R u32 Z1614 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5863 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,Z6986,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,Z7241,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4710 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,Z5557,Z1928,Z1928⟩,⟨(R u53 Z2755 53),Z6270,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4128,(R Z7448 u30 30),(R (R Z329 u79 79) u103 103)⟩,⟨(R u87 Z1218 87),(R Z5144 u103 103),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u42 Z2141 42),Z5698,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2933 121),(R Z6530 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4348 u91 91),(R Z7681 u64 64),(R u68 Z574 68)⟩,⟨Z1418,Z5361,Z1418,Z1418⟩,⟨(R u47 Z2403 47),(R Z5814 u124 124),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3246,(R Z6873 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4535 u103 103),(R Z7822 u64 64),(R (R Z809 u79 79) u96 96)⟩,⟨Z1706,(R (R Z5459 u91 91) u103 103),Z1706,Z1706⟩,⟨Z2611,Z5974,Z2611,Z2611⟩,⟨Z3559,(R Z7026 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R Z7277 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),Z4730,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1972 u110 110),Z5573,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2787 117),Z6342,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4172,(R Z7478 u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z5170,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z5725 u103 103),Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R (R Z6568 u30 30) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4380 u103 103),Z7706,(R u78 Z632 78)⟩,⟨Z1485,Z5390,Z1485,Z1485⟩,⟨(R u47 (R u15 Z2419 15) 47),Z5830,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3321,Z6908,Z3321,Z3321⟩⟩,⟨⟨Z888,Z4608,Z888,Z888⟩,⟨Z1782,(R Z5484 u91 91),Z1782,Z1782⟩,⟨Z2672,Z6042,Z2672,Z2672⟩,⟨Z3595,(R Z7106 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,(R Z7339 u110 110),(R u68 Z169 68)⟩,⟨Z1126,(R Z5093 u91 91),Z1126,Z1126⟩,⟨Z2038,(R Z5656 u103 103),Z2038,Z2038⟩,⟨Z2859,Z6418,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4277,(R Z7545 u64 64),(R u65 Z427 65)⟩,⟨Z1331,Z5188,Z1331,Z1331⟩,⟨(R u42 Z2256 42),(R (R Z5744 u103 103) u124 124),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3072,Z6666,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z699 78),Z4416,(R Z7736 u30 30),(R u78 Z699 78)⟩,⟨(R Z1548 u96 96),Z5408,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2497,Z5846,Z2497,Z2497⟩,⟨Z3380,Z6935,Z3380,Z3380⟩⟩,⟨⟨Z941,(R Z4640 u124 124),Z941,Z941⟩,⟨(R u4 Z1828 4),(R Z5501 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),Z6110,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3649,(R Z7159 u110 110),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R Z7198 u110 110),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z4680,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1883 53),(R Z5536 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2741 117),Z6206,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3879,Z7428,(R Z249 u14 14)⟩,⟨(R u87 Z1181 87),(R Z5127 u103 103),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨Z2909,Z6499,Z2909,Z2909⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4326 u91 91) u103 103),(R Z7650 u30 30),(R (R Z545 u79 79) u91 91)⟩,⟨Z1366,Z5332,Z1366,Z1366⟩,⟨(R Z2347 u111 111),Z5801,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3195,Z6791,Z3195,Z3195⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4506,(R Z7786 u64 64),(R u47 (R u15 Z720 15) 47)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5445 u91 91),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2576,(R Z5867 u124 124),Z2576,Z2576⟩,⟨Z3503,(R Z6992 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R Z7248 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z4716,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z5561,Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z6294,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4134,(R Z7457 u110 110),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z5157,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2149 42),Z5703,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2938 121),(R Z6538 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4356 u91 91),(R Z7689 u30 30),(R u68 Z583 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5366 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u47 Z2407 47),Z5818,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3261 u111 111),(R Z6883 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4539 u103 103),(R Z7832 u64 64),(R u1 Z825 1)⟩,⟨(R u42 Z1729 42),(R (R Z5463 u91 91) u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2634,Z5986,Z2634,Z2634⟩,⟨Z3568,(R Z7036 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3808,Z7285,(R u4 Z153 4)⟩,⟨Z1104,Z5074,Z1104,Z1104⟩,⟨(R Z1976 u110 110),Z5577,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2807 53),(R Z6361 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4182,(R Z7484 u110 110),(R u68 Z378 68)⟩,⟨Z1296,(R Z5175 u124 124),Z1296,Z1296⟩,⟨Z2225,(R (R Z5729 u103 103) u124 124),Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z6602,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z644,Z4393,(R Z7711 u64 64),Z644⟩,⟨Z1498,(R Z5394 u124 124),Z1498,Z1498⟩,⟨Z2454,Z5834,Z2454,Z2454⟩,⟨Z3339,(R Z6913 u110 110),Z3339,Z3339⟩⟩,⟨⟨Z901,Z4619,Z901,Z901⟩,⟨Z1790,(R Z5488 u91 91),Z1790,Z1790⟩,⟨Z2680,Z6058,Z2680,Z2680⟩,⟨Z3615,Z7119,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3856,Z7347,(R u68 Z173 68)⟩,⟨(R u87 Z1157 87),(R Z5097 u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2052,(R (R Z5660 u103 103) u124 124),Z2052,Z2052⟩,⟨(R Z2881 u64 64),(R Z6434 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,Z4282,(R Z7577 u64 64),Z436⟩,⟨Z1337,Z5192,Z1337,Z1337⟩,⟨Z2275,(R Z5748 u103 103),Z2275,Z2275⟩,⟨(R (R Z3078 u58 58) u64 64),Z6682,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4420,(R Z7743 u30 30),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1557 32),Z5414,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5851 u124 124),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3413,Z6940,Z3413,Z3413⟩⟩,⟨⟨(R u87 Z956 87),Z4645,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),(R Z5505 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6126,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,(R Z7172 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,Z7227,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z4688,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z5540 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),Z6226,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3883,Z7435,(R u78 Z263 78)⟩,⟨(R u32 Z1197 32),Z5134,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2121 121),(R Z5690 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z6514,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4336 u91 91),Z7658,(R u4 Z554 4)⟩,⟨Z1398,Z5338,Z1398,Z1398⟩,⟨(R u42 Z2353 42),Z5805,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3206,Z6833,Z3206,Z3206⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4511,Z7801,(R u47 (R u15 Z724 15) 47)⟩,⟨(R u1 Z1663 1),(R Z5449 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z5871,Z2598,Z2598⟩,⟨Z3527,Z7003,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3784,Z7259,Z88⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4720,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1949,Z5565,Z1949,Z1949⟩,⟨(R u53 Z2763 53),(R Z6309 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4148 u103 103),(R Z7464 u110 110),(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),(R Z5162 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u42 Z2159 42) u58 58),Z5707,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u121 Z2944 121),(R Z6549 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4362 u91 91),(R Z7695 u30 30),(R u68 Z590 68)⟩,⟨Z1464,(R Z5371 u103 103),Z1464,Z1464⟩,⟨(R u47 (R u15 Z2411 15) 47),Z5822,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3298,Z6890,Z3298,Z3298⟩⟩,⟨⟨(R u65 Z845 65),(R Z4548 u103 103),(R (R Z7845 u64 64) u110 110),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R Z5476 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z6002,Z2661,Z2661⟩,⟨Z3575,Z7048,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,Z7295,(R u68 Z161 68)⟩,⟨Z1115,Z5081,Z1115,Z1115⟩,⟨Z1984,(R Z5581 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6378,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4187,(R Z7512 u30 30),(R u1 Z392 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5180 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2239,(R (R Z5735 u103 103) u124 124),Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6622,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4405,(R Z7719 u110 110),(R u78 Z681 78)⟩,⟨Z1533,Z5399,Z1533,Z1533⟩,⟨(R u47 Z2459 47),Z5838,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨Z914,Z4626,Z914,Z914⟩,⟨(R Z1814 u103 103),(R Z5493 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2689,Z6074,Z2689,Z2689⟩,⟨Z3619,(R Z7127 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3861,(R Z7352 u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),(R Z5101 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2067,Z5673,Z2067,Z2067⟩,⟨Z2895,(R Z6454 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R Z461 u14 14),Z4296,(R Z7626 u64 64),(R Z461 u14 14)⟩,⟨Z1343,(R Z5318 u91 91),Z1343,Z1343⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5752 u103 103),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6697 u64 64) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4481,(R (R Z7750 u30 30) u110 110),(R u15 Z708 15)⟩,⟨(R u15 Z1565 15),(R Z5419 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2506 u110 110),Z5855,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3422,(R Z6945 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z976 4),Z4652,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z5521 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6142,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3691,Z7179,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38531 ok38531)
