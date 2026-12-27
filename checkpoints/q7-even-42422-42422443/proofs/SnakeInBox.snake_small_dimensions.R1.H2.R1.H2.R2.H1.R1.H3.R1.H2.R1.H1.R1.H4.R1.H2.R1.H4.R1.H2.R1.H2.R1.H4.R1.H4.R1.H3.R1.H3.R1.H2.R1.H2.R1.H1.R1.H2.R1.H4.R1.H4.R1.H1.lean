import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s38205 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 8560280143281303289912) (lf 90117)) (node (lf 125906229469349) (lf 131951999451182) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093574) (lf 9371981930616901648462) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1126030763894587562) (lf 828759092217905164) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1384593) (lf 10604306478) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 1080990365010231398) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704933443) (lf 124807186710540) (lf 5704933443) (lf 5704933443)) (node (lf 2007157) (lf 1153042460416114702) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 981883680853491717) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 8855256909476329340980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287405265141786) (lf 1022413883174158368) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9445881521099734106302) (lf 846759199626461206) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073901723) (lf 119852807913477) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 8412724203990356328502) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 103360737558588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3178857) (lf 1153030368875036732) (lf 1204359)) (node (lf 819747502366670982) (lf 963870386419318838) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1777865) (lf 1080989262411497556) (lf 1777865) (lf 1777865)) (node (lf 17114734831) (lf 104459913379852) (lf 17114734831) (lf 17114734831))) (node (node (lf 1206973497100812292) (lf 125354929856612) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959857203) (lf 1008906378532012078) (lf 3959857203) (lf 3959857203)) (node (lf 64327135043605) (lf 1022418280012775438) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 7010555462912068419604) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 837769595174993974) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 963869282075836468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810651) (lf 1022424878559035428) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 7010609509406131847194) (lf 3547567) (lf 3547567))) (node (node (lf 120958896783508) (lf 981902375571374166) (lf 120958896783508) (lf 120958896783508)) (node (lf 139650796044446) (lf 9371873833230728282170) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407143297191) (lf 124807723860036) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522871) (lf 828753597209968678) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1351813) (lf 3424627) (lf 1153030369009254462) (lf 1351813)) (node (lf 11342766245) (lf 113260301549646) (lf 11342766245) (lf 11342766245)) (node (lf 1810635) (lf 9372026971011221946454) (lf 1810635) (lf 1810635)) (node (lf 17248952553) (lf 8559982882616152113166) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 102263507337262) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 981897974504865838) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1022424877485293588) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985273) (lf 1153025968144105492) (lf 17248985273) (lf 17248985273))) (node (node (lf 5972959257) (lf 927843786880041018) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 9371972909123995729972) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051161) (lf 140752723427366) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244303) (lf 7231916398394055458848) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802154638) (lf 1144034161046044762) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659625) (lf 140754334580840) (lf 128108608659625) (lf 128108608659625)) (node (lf 3547567) (lf 8560118009296671146032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3408255) (lf 1153049061244076102) (lf 335889)) (node (lf 1532075) (lf 1026938373388664918) (lf 1532075) (lf 1532075)) (node (lf 1695889) (lf 9372026976508780085344) (lf 1695889) (lf 1695889)) (node (lf 2023669) (lf 8117360104038119899150) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 126452897726510) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025317) (lf 1035947767908483118) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 1044959918186889238) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056379) (lf 6493992586751244533782) (lf 2056379) (lf 2056379))) (node (node (lf 1270064574753816586) (lf 1080966172666970117) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029098) (lf 963870381587464246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345441441) (lf 1022421581366280248) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195163) (lf 8117423164328507850784) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 1144039658738401380) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 1080977167783460942) (lf 56630151028807) (lf 56630151028807)) (node (lf 909411) (lf 720660604922314764) (lf 909411) (lf 909411)) (node (lf 3424597) (lf 8117540266714912718896) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 7231979464182001549372) (lf 155659)) (node (lf 30239724216359) (lf 927840489888661556) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 1080981565829988436) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 990888681219162124) (lf 1957999) (lf 1957999))) (node (node (lf 1646761) (lf 100066162434102) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 837768490630152238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 124809065988108) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 6493929535256949604372) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 1008905281637974068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 7896044232040197341236) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820241098) (lf 1022421579755667488) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249067249) (lf 1153025968278323222) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832378011) (lf 123154362794068) (lf 14832378011) (lf 14832378011)) (node (lf 8523341871) (lf 8486529194683838267446) (lf 8523341871) (lf 8523341871)) (node (lf 1099005867797004452) (lf 140750105632828) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359023) (lf 7010609514903689986084) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3309929) (lf 990895278423507004) (lf 1335435)) (node (lf 1035927981061849222) (lf 1035927980457377846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107553867) (lf 1144046255204073556) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 17180639244) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 131951999623280) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 1144014369366392878) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726246480931749908) (lf 124804099981326) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023607) (lf 1153018271562596372) (lf 2023607) (lf 2023607))) (node (node (lf 7896026202252887867526) (lf 963870384875814966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 1080962874132299828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 1044959919126413348) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 855768597904474138) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282395) (lf 1080981565829988357) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228358177) (lf 1026922976333430842) (lf 4228358177) (lf 4228358177)) (node (lf 8781695141208057757862) (lf 1022435875957178438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309881) (lf 8117414160427787976742) (lf 3309881) (lf 3309881)))) (node (node (node (lf 188423) (lf 3449251) (lf 990896377935134782) (lf 188423)) (node (lf 11879653541) (lf 1026933975342153806) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 9371954915616207143002) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731804336) (lf 8117288046444081840142) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2214731789) (lf 8926167086) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 1144027563506122798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 124804502634516) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248887001) (lf 1153030366190682132) (lf 17248887001) (lf 17248887001))) (node (node (lf 12416393367) (lf 963872580610506757) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 8043618185729653817398) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457348696) (lf 1022420481317765168) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195157) (lf 792721501656055840) (lf 3195157) (lf 3195157))) (node (node (lf 6509830161) (lf 1035951066443415557) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 8486511182484352008250) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 78071633920012) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 1153024870511509552) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598057) (lf 3539327) (lf 140752253075548) (lf 598057)) (node (lf 11879669925) (lf 1008926173902405722) (lf 11879669925) (lf 11879669925)) (node (lf 16174932113) (lf 9372026979807314968678) (lf 16174932113) (lf 16174932113)) (node (lf 2007219) (lf 8117396132835138928654) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 139647037456430) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1035951066443415598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 1022413882771505178) (lf 14564384969) (lf 14564384969)) (node (lf 208914994659388) (lf 747680007824130070) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10671579275) (lf 1144016568994218042) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 1080963973643927606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 124806918553656) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 8560172043696106668064) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 1144046255673950320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 8855401038958056620110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 747685501624123404) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 1153042462697816112) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 855787289602146364) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1008905283181477940) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 1035947767908483156) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 882806686598234124) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 102265185689658) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 1008905279020367918) (lf 7583703081) (lf 7583703081)) (node (lf 981902380672499858) (lf 17181925388) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007221) (lf 1153006176934510612) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 1035926877187244037) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 8486340042399976734772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020317460381850) (lf 1022438072430329888) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304291786976) (lf 990874387702579222) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12684894357) (lf 126450682986501) (lf 12684894357) (lf 12684894357)) (node (lf 69823216672815) (lf 9371981917422762115126) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029808136231) (lf 1022435875420307518) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522863) (lf 140748494979108) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597603) (lf 3285391) (lf 140750105591868) (lf 1597603)) (node (lf 3825541159) (lf 102265185271866) (lf 3825541159) (lf 3825541159)) (node (lf 1794251) (lf 8486511197877514797142) (lf 1794251) (lf 1794251)) (node (lf 13577312605488510992432) (lf 1153002877996924942) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593105863866925062) (lf 139648581034110) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12282388627) (lf 981886979388424238) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1022405086275698708) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 1153022669609173012) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 1026920779524898870) (lf 1677910037) (lf 1677910037)) (node (lf 3825639465) (lf 9371909858729212428340) (lf 3825639465) (lf 3825639465)) (node (lf 52232909938767) (lf 1022418281623388198) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 140747823890458) (lf 3178765) (lf 3178765))) (node (node (lf 87421577519247) (lf 1026940568519524357) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107697) (lf 8043744288718243676218) (lf 4094107697) (lf 4094107697)) (node (lf 62129454243941) (lf 140754334302278) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 855775194974240806) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3391869) (lf 1153049060707205182) (lf 1237127)) (node (lf 15637815465) (lf 119857371365460) (lf 15637815465) (lf 15637815465)) (node (lf 13893197967) (lf 8855473103149164445786) (lf 13893197967) (lf 13893197967)) (node (lf 958515) (lf 8560027918612425900046) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 119852807602181) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 131948912214062) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022405086409916438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153056760913527000) (lf 1153049057888632852) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14563877013) (lf 981886982274367546) (lf 14563877013) (lf 14563877013)) (node (lf 11584834534455804051482) (lf 8855274924974350483510) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305049) (lf 1022435874480783408) (lf 15101305049) (lf 15101305049)) (node (lf 3326229) (lf 828750298675085344) (lf 3326229) (lf 3326229))) (node (node (lf 15100813471) (lf 1144037459715145824) (lf 15100813471) (lf 15100813471)) (node (lf 11953940559313576148996) (lf 8855464078357723643962) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 792714901499052044) (lf 15638241449) (lf 15638241449)) (node (lf 3211591) (lf 1153025970023153712) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253511) (lf 9060384773) (lf 1253511) (lf 1253511)) (node (lf 103365905563812) (lf 1144034162723766362) (lf 103365905563812) (lf 103365905563812)) (node (lf 1843345) (lf 124804636262412) (lf 1843345) (lf 1843345)) (node (lf 2023603) (lf 846754801579950094) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 837768495663366196) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1080989262411497518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905540248) (lf 1022424877887946778) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884563640414) (lf 792716004097916950) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698111123) (lf 981897977524863054) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 8412679167994082541622) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 855787289937690684) (lf 1892579) (lf 1892579)) (node (lf 3293473) (lf 1153030366995988512) (lf 3293473) (lf 3293473))) (node (node (lf 88255274414891845003001860) (lf 102265185058862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 8855419053356566134862) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056431) (lf 990879885126008844) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 7010609525898806263864) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1153029269363392572) (lf 1204357)) (node (lf 100616656707747) (lf 1144013272002838580) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638012103) (lf 1035951066443415636) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 855787287454646284) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 117658348478550) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 927841584031383598) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076821) (lf 1022405085873045518) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 1153009475469443092) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171548823) (lf 1080962875541815348) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 8043708256622689763380) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 140754333990944) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 1153049058022850582) (lf 3293443) (lf 3293443))) (node (node (lf 103364831690900) (lf 139646433132549) (lf 103364831690900) (lf 103364831690900)) (node (lf 140200551833759) (lf 8043708259921224646714) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407277777095) (lf 140754334236734) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 8560081975002093977638) (lf 3522869) (lf 3522869)))) (node (node (node (lf 172037) (lf 3457393) (lf 882809986878046270) (lf 172037)) (node (lf 7046766629) (lf 1026922980225876026) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 8855464093750886432854) (lf 13893197963) (lf 13893197963)) (node (lf 16175194345) (lf 6789077437138304417806) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600770206283894702214) (lf 100059182383109) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 1080966172666970158) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1022418280415428628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001657) (lf 7231979442191768993812) (lf 17249001657) (lf 17249001657))) (node (node (lf 2214797333) (lf 1080963975187660854) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974297) (lf 9371927873127721943092) (lf 101717107974297) (lf 101717107974297)) (node (lf 12913153249393756520526) (lf 1022424878693253158) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293453) (lf 6494001599448057430048) (lf 3293453) (lf 3293453))) (node (node (lf 7010483411371519295630) (lf 1035947770123173978) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969646010416) (lf 8855401027962940342330) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 13282160193960348811304) (lf 140754334449752) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3350935) (lf 1153042462026727462) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204807) (lf 3506557) (lf 1153049061109858372) (lf 204807)) (node (lf 3959808043) (lf 131951999451220) (lf 3959808043) (lf 3959808043)) (node (lf 1071970524325265550) (lf 8855464099248444571744) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811091) (lf 1153012773601722382) (lf 811091) (lf 811091))) (node (node (lf 1450129) (lf 123154362794030) (lf 1450129) (lf 1450129)) (node (lf 99517816152213) (lf 1035945568885194798) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1022424877619511318) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153056760108089528) (lf 6493974572352735019030) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269787) (lf 1026922978548154426) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 8265069186607118663734) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304993) (lf 140752723509296) (lf 15101304993) (lf 15101304993)) (node (lf 3277079) (lf 7969840204539308245024) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821472912) (lf 1080989262411497477) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369576645) (lf 9372026955618059157562) (lf 15369576645) (lf 15369576645)) (node (lf 909421) (lf 140747420631052) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 1153029268558086192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253509) (lf 131950455947269) (lf 1253509) (lf 1253509)) (node (lf 12617908388) (lf 1144037461258649696) (lf 12617908388) (lf 12617908388)) (node (lf 1080987069697294480) (lf 124805710135308) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 98964972666932) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1144046255204073518) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955625001034) (lf 140752723329050) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 14093884494345342271550) (lf 8560117995003019984918) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 102815008776339) (lf 1144027563976278094) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548475) (lf 8412697182392592056374) (lf 1548475) (lf 1548475)) (node (lf 57731139018789) (lf 891816086956720188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 140748226543648) (lf 3260709) (lf 3260709))) (node (node (lf 15369281699) (lf 119857371365422) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 9371954909019137376334) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 828752495148040204) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 8560145035292481929272) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3244383) (lf 1153042463234687032) (lf 90119)) (node (lf 15369412773) (lf 139648580960302) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 9372026966613175435342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 846773490995822604) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646737) (lf 98966650789940) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 1144040759793533030) (lf 34637770711055) (lf 34637770711055)) (node (lf 5704933395) (lf 124807320944652) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 140747018584078) (lf 958565) (lf 958565))) (node (node (lf 10182981059645284720644) (lf 981883683739484212) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730988573316399126) (lf 9371765743541136310324) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 1022418281220735008) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118619838) (lf 1153024868766679062) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8043618172539877081226) (lf 119855693643860) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341883) (lf 8486511180285328752694) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 124807186989116) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 1153018272636338212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3211625) (lf 8117540273311982485564) (lf 1335431)) (node (lf 1035920284480454790) (lf 981884784928833590) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1908937) (lf 1144039658134208596) (lf 1908937) (lf 1908937)) (node (lf 16175194319) (lf 140750239547404) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 125354929872996) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959873587) (lf 1026920777309929518) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 846754801915494414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089207) (lf 7305703368091958116372) (lf 2089207) (lf 2089207))) (node (node (lf 118209782210711) (lf 837769595309211702) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 981883680853753908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 1022425978070679588) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 1153024869035114522) (lf 3383707) (lf 3383707))) (node (node (lf 120958896832660) (lf 1026938371845161046) (lf 120958896832660) (lf 120958896832660)) (node (lf 139650796011678) (lf 963872580610719802) (lf 139650796011678) (lf 139650796011678)) (node (lf 135805189808295) (lf 1044959921273897028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178809) (lf 8560118003799113007142) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1613957) (lf 3473779) (lf 8117540274411494113342) (lf 1613957)) (node (lf 11879653543) (lf 963883580558852174) (lf 11879653543) (lf 11879653543)) (node (lf 1810629) (lf 8412724223781565628506) (lf 1810629) (lf 1810629)) (node (lf 141303419314353) (lf 1153006176531857422) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1140973581) (lf 102263641554990) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 1008919572671741998) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1022425976996937748) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 7305793440084505690132) (lf 16443580633) (lf 16443580633))) (node (node (lf 5973155865) (lf 102260219002885) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 8855473082258443518004) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 140754334040102) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687))) (node (node (lf 855771350710796430) (lf 1144034161180262490) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 16175145191) (lf 720654007852449804) (lf 16175145191) (lf 16175145191)) (node (lf 3178821) (lf 1153022671488221232) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598033) (lf 3441023) (lf 990910671586295896) (lf 598033)) (node (lf 1400971) (lf 1035945572643422294) (lf 1400971) (lf 1400971)) (node (lf 15101190345) (lf 8855473108646722584676) (lf 15101190345) (lf 15101190345)) (node (lf 2056437) (lf 8560081961807954444302) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 131950321729582) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 1080983764853276718) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210438467608) (lf 140752723296278) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7852630109) (lf 6494001593950499291158) (lf 7852630109) (lf 7852630109))) (node (node (lf 1270064576834265106) (lf 1080966174076698682) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150620029082) (lf 981884780365381686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821409) (lf 1022424879901212728) (lf 17248821409) (lf 17248821409)) (node (lf 3244315) (lf 855771896439357472) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1144027563506171982) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 792718200033984524) (lf 909387) (lf 909387)) (node (lf 3490133) (lf 972874282844225584) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7305766440476973973564) (lf 286731)) (node (lf 56628540153895) (lf 98966650388532) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 1144031961552699476) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 140749299908620) (lf 7584211047) (lf 7584211047))) (node (node (lf 7379454317793767374980) (lf 102265185058821) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 927840484519739438) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 15234482188) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 6789077440436839301140) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8043618184630142189620) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020867820241050) (lf 1022424878290599968) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249067233) (lf 891795195900248086) (lf 17249067233) (lf 17249067233))) (node (node (lf 12684845205) (lf 125351037140997) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148527) (lf 8855464076158700388406) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099004218327990436) (lf 140752723607612) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408175) (lf 1153024869706203172) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3342697) (lf 8560280145480326545468) (lf 1597579)) (node (lf 1384489) (lf 1080963976731164726) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 8265123247394833252438) (lf 6107521035) (lf 6107521035)) (node (lf 1144046262788341966) (lf 140753058463756) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9961448974183116652550) (lf 131951999639664) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 927843783054671918) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 1044959917650018318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783975) (lf 7010591491709087449108) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551489900678) (lf 981884780365135877) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 1144013269855010868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001999) (lf 140752723410980) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 1153025968546758682) (lf 3260681) (lf 3260681))) (node (node (lf 88521357582479) (lf 1144031962157006934) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228325425) (lf 1035930175722389562) (lf 4228325425) (lf 4228325425)) (node (lf 9076843046387410583718) (lf 124807858077766) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326265) (lf 846767995719483430) (lf 3326265) (lf 3326265)))) (node (node (node (lf 319495) (lf 3187075) (lf 1153042463637340222) (lf 319495)) (node (lf 12416524453) (lf 1035941174596911182) (lf 12416524453) (lf 12416524453)) (node (lf 12322920488879339946054) (lf 8486529214475047567450) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 974965) (lf 8560009904213916385294) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 9060384814) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 119852807913518) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068102) (lf 1044959918052671508) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248886969) (lf 1153042460818767892) (lf 17248886969) (lf 17248886969))) (node (node (lf 14563877015) (lf 963872583764852794) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 8264979114614571089974) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 1022421580829409328) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227925) (lf 8560081971703559094304) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455625232) (lf 1035951068658057312) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 8855446063959214129210) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 140747017928716) (lf 15638257833) (lf 15638257833)) (node (lf 3293509) (lf 8117423173124600873008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605869320014184452) (lf 10604306437) (lf 1153049062720471132) (lf 79791760605869320014184452)) (node (lf 12685025451) (lf 1026940572411920474) (lf 12685025451) (lf 12685025451)) (node (lf 1843401) (lf 138001326563388) (lf 1843401) (lf 1843401)) (node (lf 2056439) (lf 8560117990604973473806) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 819754097153851444) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1080987063388209198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1022418280818081818) (lf 14564384921) (lf 14564384921)) (node (lf 208914457788476) (lf 6789194535126662774806) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12550660251) (lf 113255335444485) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 1144014369366638646) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 1044959920468590648) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 1153029267484344352) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 1144046255808168048) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 9371909873022863589454) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 792721498568917004) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 1044931877553291312) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 8560145037491505184828) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1026919681690992692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1080983764853276756) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 891813885987192844) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812062219) (lf 113260301967438) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 1080962874132037678) (lf 7583703057) (lf 7583703057)) (node (lf 51132995624981) (lf 1022398488803180558) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547829) (lf 6493974571253223391252) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777044238889312262) (lf 1035926879268028468) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802102669463) (lf 8855274923874838855732) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 124805307940896) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1153042460952985622) (lf 3162371) (lf 3162371))) (node (node (lf 14832378005) (lf 126452763508820) (lf 14832378005) (lf 14832378005)) (node (lf 105015911309471) (lf 9372026953419035902006) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798918) (lf 124807321206846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 6789194543922755797030) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 1153049060572987452) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 963872585442574394) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 8855446079352376918102) (lf 1663115) (lf 1663115)) (node (lf 1657386792662171696) (lf 5903633721598635327502) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 113810124972175) (lf 98959536537605) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824099) (lf 1008908577555300398) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1022407285298987028) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7010609506107596963860) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797335) (lf 1035927978779656246) (lf 2214797335) (lf 2214797335)) (node (lf 3825639449) (lf 8265123228703135580212) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451415) (lf 846767996055027750) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 1153049058291286042) (lf 3195149) (lf 3195149))) (node (node (lf 105014032031895) (lf 1026940570734198874) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094107681) (lf 8265105217603160948794) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243913) (lf 124809066037336) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 1153025969352065062) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1153030369411907652) (lf 1368199)) (node (lf 15637881001) (lf 123155906297940) (lf 15637881001) (lf 15637881001)) (node (lf 16040714439) (lf 9371981937213971415130) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 1153011674090078222) (lf 974947) (lf 974947))) (node (node (lf 1187983) (lf 119855693643822) (lf 1187983) (lf 1187983)) (node (lf 101716973740181) (lf 139646433132590) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270018969750) (lf 1022418280549646358) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153056760913526968) (lf 6493947550754970746902) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12416458905) (lf 981886982408585274) (lf 12416458905) (lf 12416458905)) (node (lf 11584834534455803985946) (lf 9371783759039157452854) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 141302345474265) (lf 1022438073504071728) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162391) (lf 8560118000500578123808) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954577) (lf 1035953265466703877) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681115941660810297348) (lf 9371972912422530613306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145161) (lf 882786895388639244) (lf 16175145161) (lf 16175145161)) (node (lf 3227975) (lf 7305793455477668479024) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384583) (lf 8926167047) (lf 1384583) (lf 1384583)) (node (lf 11812552868) (lf 1026943870946803808) (lf 11812552868) (lf 11812552868)) (node (lf 1974417) (lf 124804904730636) (lf 1974417) (lf 1974417)) (node (lf 2056419) (lf 1153024868229808142) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 837768495797583924) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1144039658134208558) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1022425977399590938) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 1153018271696814102) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12550627467) (lf 1008919575289135182) (lf 12550627467) (lf 12550627467)) (node (lf 499765) (lf 8855401025763917086774) (lf 499765) (lf 499765)) (node (lf 1859779) (lf 1022421581634715708) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 1153040262600785952) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927599102173188) (lf 113260301500462) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127008023060679) (lf 9371927887421373104206) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1044923081459761164) (lf 1958091) (lf 1958091)) (node (lf 3293529) (lf 8117414170323392626744) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 7969885255928744820796) (lf 1335429)) (node (lf 127004935774371) (lf 837769596852715574) (lf 127004935774371) (lf 127004935774371)) (node (lf 1646789) (lf 1080987063388209236) (lf 1646789) (lf 1646789)) (node (lf 8523735087) (lf 990895278289027084) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 119857371365381) (lf 11476885643) (lf 11476885643)) (node (lf 131953274978448) (lf 100061195714606) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972254741) (lf 1022407284896333838) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 7010501419716539875348) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 1080962875676033076) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8265069185507607035956) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 1022408385884373028) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 6493974574551758274586) (lf 3326211) (lf 3326211))) (node (node (lf 120957017735316) (lf 139646903238740) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015844192414) (lf 8265069188806141919290) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407277777063) (lf 1022425980218163268) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408183) (lf 1153018272770555942) (lf 3408183) (lf 3408183)))) (node (node (node (lf 303109) (lf 3482023) (lf 1153029269497610302) (lf 303109)) (node (lf 3825606697) (lf 1035930179480633402) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 9371972927815693402198) (lf 14698504387) (lf 14698504387)) (node (lf 17248952559) (lf 7305586271203111387150) (lf 17248952559) (lf 17248952559))) (node (node (lf 927820697673220230) (lf 100064484048942) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 29140480991253) (lf 1144016568389681198) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 846758100450377748) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577798361) (lf 7969849205141493235732) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410069) (lf 1144014369836744758) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 8486511179185817124916) (lf 12416639157) (lf 12416639157)) (node (lf 12913288357932669026382) (lf 1022425978204897318) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326221) (lf 8560036935707285307424) (lf 3326221) (lf 3326221))) (node (node (lf 720663361889681550) (lf 1080983766262743130) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1441185969646010400) (lf 9371909862027747311674) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 13282160193960214593576) (lf 140754334482524) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375425) (lf 1153049059096592422) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598023) (lf 3539325) (lf 8117540278809540624454) (lf 598023)) (node (lf 3959775267) (lf 139648580960340) (lf 3959775267) (lf 3959775267)) (node (lf 1695945) (lf 9371972933313251541088) (lf 1695945) (lf 1695945)) (node (lf 811059) (lf 6789194530728616263694) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 125353251864622) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1080981565829988398) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 1022425977131155478) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153055660596461752) (lf 6789122477532624715798) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 50031738707987) (lf 1026922978682372154) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 8412643139197063512118) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345474209) (lf 140754334122032) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293463) (lf 8117414157129253093408) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 1080989263820882020) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 963883575726997582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 720658405899026444) (lf 893027) (lf 893027)) (node (lf 3408207) (lf 8117459201921619902512) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384581) (lf 10603577349) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 1035953269224816740) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 124806381305868) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1153029266276384782) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 98961684070407) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 6863008549512073887796) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625000986) (lf 140754333941786) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141304358953151) (lf 7010609507207108591638) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120407194820755) (lf 1144027564110495822) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548469) (lf 8486484158687564480566) (lf 1548469) (lf 1548469)) (node (lf 107598678076773038304280644) (lf 972880880249536572) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 1153049058693939232) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436579) (lf 123155906297902) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 8855464089352839921742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 140748494503948) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 1153025970560024632) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 1044936275599802424) (lf 155655)) (node (lf 8412526037914533249156) (lf 819754098831573044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 981902372551442516) (lf 1646665) (lf 1646665)) (node (lf 925805) (lf 882802288551657484) (lf 925805) (lf 925805))) (node (node (lf 1384601) (lf 98966650806324) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1144046257351671920) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 124807723646988) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 1153049057485979662) (lf 958549) (lf 958549))) (node (node (lf 12147925139) (lf 981883683873701940) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091763) (lf 7600896326860307644468) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733439131) (lf 846764697520144416) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118554302) (lf 8117423158830949711894) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805797013) (lf 119855827861588) (lf 10805797013) (lf 10805797013)) (node (lf 4228309039) (lf 8855446061760190873654) (lf 4228309039) (lf 4228309039)) (node (lf 128108474179749) (lf 1044938474623098940) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 7010591500505180471332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3228009) (lf 972880879913992252) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1008906382693105718) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 1080990361923141716) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 140750776483852) (lf 17114718439) (lf 17114718439))) (node (node (lf 147335430619140) (lf 126454441500774) (lf 147335430619140) (lf 147335430619140)) (node (lf 12282405043) (lf 1035927976698888238) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 1022424877082640398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023655) (lf 8117360107336654782484) (lf 2023655) (lf 2023655))) (node (node (lf 6715326495144419672198) (lf 927841587856785462) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 1008905279020630068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1022435873675477028) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 7305766421785276301338) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615255) (lf 1035945570965700694) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228358201) (lf 981886979388637242) (lf 4228358201) (lf 4228358201)) (node (lf 9076870068535266394310) (lf 140752723673156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211577) (lf 1153022670817132582) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3539315) (lf 972881979425620030) (lf 1105927)) (node (lf 12416524455) (lf 981897979068366926) (lf 12416524455) (lf 12416524455)) (node (lf 14765605060) (lf 8486511200076538052698) (lf 14765605060) (lf 14765605060)) (node (lf 16175145137) (lf 6493974567954688507918) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731791) (lf 113258623778862) (lf 2214731791) (lf 2214731791)) (node (lf 93089501971846011145191444) (lf 1035941170838618158) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 1022435872601735188) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443580601) (lf 1153029266679037972) (lf 16443580601) (lf 16443580601))) (node (node (lf 10268893333) (lf 102263507550266) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 9372026952319524274228) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332690018337) (lf 1022418282294476848) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 7969786161343779700768) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1026943869269082208) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 9371927876426256826426) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 792711602964119564) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195205) (lf 7010609521500759752752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335897) (lf 3473791) (lf 1153042465382170712) (lf 335897)) (node (lf 12550758563) (lf 1080981568917209174) (lf 12550758563) (lf 12550758563)) (node (lf 16175079631) (lf 9371981942711529554020) (lf 16175079631) (lf 16175079631)) (node (lf 2007267) (lf 1153018271159943182) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 131950455947310) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 1144034160575987758) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210304249880) (lf 140754333909014) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 208914994790492) (lf 6936723451720333836310) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1270064576834265098) (lf 1080966174210916410) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227824150619963546) (lf 1008906378532257846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214430691488) (lf 1022425979412856888) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277083) (lf 1153025968949411872) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1144040758115811430) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 8043744299713359953998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 140747823333388) (lf 909355) (lf 909355)) (node (lf 3539285) (lf 1153040263674527792) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 7969849227131725791292) (lf 548875)) (node (lf 30239724199971) (lf 963869286907691060) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286981) (lf 1008926169741606996) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 846777889042399244) (lf 8523751535) (lf 8523751535))) (node (node (lf 1138699) (lf 102265185673274) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 98961684070446) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 127558583386124) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 1153003977911222292) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256632912558071889926) (lf 1026919677798285319) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 8264979113515059462196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820175514) (lf 1022425977802244128) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304358904033) (lf 8560181045397803286550) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14832328853) (lf 125353251864660) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705591) (lf 9371972910223507357750) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 140754334220348) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 1153029267752779812) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3359083) (lf 1153042463503122492) (lf 1335443)) (node (lf 2751782949) (lf 1144014371514466358) (lf 2751782949) (lf 2751782949)) (node (lf 1695947) (lf 8855419057754612645974) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 6493920524759159963662) (lf 1974385) (lf 1974385))) (node (node (lf 9961593089371192508422) (lf 139648580960261) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550856883) (lf 102260219002926) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 140752723230734) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 8117396136133673811988) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551422750854) (lf 981884783385329718) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 8043744285419708792884) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 140754334023716) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 1153030366593335322) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282391) (lf 1008926172224684122) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228325409) (lf 1080966172667183162) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 1044959921408114758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 1153024869840420902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3219847) (lf 1044939574134685758) (lf 581639)) (node (lf 15637749925) (lf 1080977170870698062) (lf 15637749925) (lf 15637749925)) (node (lf 12322920488879339945998) (lf 8855464095949909688410) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 958563) (lf 1153009475066789902) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 117656670355502) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593222676) (lf 123151745450030) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 972895731106496662) (lf 140752723279892) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248755897) (lf 1044916484390502420) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805780629) (lf 963872583899070522) (lf 10805780629) (lf 10805780629)) (node (lf 32439015923739) (lf 8412553067204515938358) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457348640) (lf 1022424879364341808) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277077) (lf 1153018272367902752) (lf 3277077) (lf 3277077))) (node (node (lf 10805829785) (lf 1080987064931844192) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 720657306387382284) (lf 16175145189) (lf 16175145189)) (node (lf 3342661) (lf 855780692532379696) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1106053) (lf 98965106622469) (lf 1106053) (lf 1106053)) (node (lf 12684976293) (lf 1035947771666677850) (lf 12684976293) (lf 12684976293)) (node (lf 1974473) (lf 124804099325964) (lf 1974473) (lf 1974473)) (node (lf 2023651) (lf 1153022669206519822) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 819754097288069172) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1144037459110920238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 846761398985261082) (lf 15101272265) (lf 15101272265)) (node (lf 1711431637323710524) (lf 7010555464011580047382) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14698143899) (lf 113258623828046) (lf 14698143899) (lf 14698143899)) (node (lf 4094124085) (lf 8043744286519220420662) (lf 4094124085) (lf 4094124085)) (node (lf 811043) (lf 140752723574840) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 8117459193125526880288) (lf 3244321) (lf 3244321))) (node (node (lf 10773132748219717271556) (lf 98966650126382) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821735768159698950) (lf 8265123242996786741326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164704931299370) (lf 828750296124751884) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3211609) (lf 140749300285488) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 1153025970828460092) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1035926880945750068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646791) (lf 1144034160575987796) (lf 1646791) (lf 1646791)) (node (lf 7449927759) (lf 1044936275599491084) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 10603888645) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 1144013269854748718) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 1022399588314824718) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 6789122476433113088020) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 1035926879402246196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841255) (lf 9371783757939645825076) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332555817045) (lf 1044959918857977888) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195139) (lf 1044917583902130198) (lf 3195139) (lf 3195139))) (node (node (lf 14832607393) (lf 131948912214021) (lf 14832607393) (lf 14832607393)) (node (lf 140200551866551) (lf 927843783457488954) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 138001460740158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 6936768496512700645414) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3408241) (lf 7969876249829001691198) (lf 1089541)) (node (lf 3288670245) (lf 981886983952089146) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 9371954913417183887446) (lf 13893198019) (lf 13893198019)) (node (lf 1657386792662138928) (lf 6124994650483552600078) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 113810124955787) (lf 98964972404782) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824083) (lf 1026922976333217838) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1022408384810631188) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 846758100114833428) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 1035927978913873974) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 8486484157588052852788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364451407) (lf 1022420480646676518) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 6493992592248802672672) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 1026940570868416602) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094042145) (lf 8412679170193105797178) (lf 4094042145) (lf 4094042145)) (node (lf 62129454227529) (lf 1044959922616074328) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 1153030367398641702) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3441021) (lf 1153042464039993412) (lf 1630343)) (node (lf 8560118009301034123428) (lf 125354929586260) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893165199) (lf 9372026973210245202010) (lf 13893165199) (lf 13893165199)) (node (lf 974931) (lf 6936723447322287325198) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 119855827861550) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 981902372551442478) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108003719927611542) (lf 846759199962005526) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153056760913395896) (lf 7010456384819777716246) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14563942553) (lf 1008908580038639674) (lf 14563942553) (lf 14563942553)) (node (lf 11584825526706189451290) (lf 7896134305132256542774) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890961569) (lf 1044959919931719728) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211543) (lf 1153022670414479392) (lf 3211543) (lf 3211543))) (node (node (lf 15100813465) (lf 1035953267547095140) (lf 15100813465) (lf 15100813465)) (node (lf 11953940565910645915652) (lf 8855473085556978401338) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 81370168852492) (lf 16175145129) (lf 16175145129)) (node (lf 3260743) (lf 882802290296651824) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 119855827861509) (lf 1646727) (lf 1646727)) (node (lf 12617908394) (lf 1035951070201561184) (lf 12617908394) (lf 12617908394)) (node (lf 16175079625) (lf 124805307432972) (lf 16175079625) (lf 16175079625)) (node (lf 2056403) (lf 8117423154432903200782) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 927840488210939956) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 1080990361923141678) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 124804905287706) (lf 52233044189211) (lf 52233044189211)) (node (lf 1720444884563509310) (lf 6936804516513626652694) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698111115) (lf 1035941173053407310) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 9371909859828724056118) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 882808887701962812) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 990879885260718112) (lf 3195173) (lf 3195173))) (node (node (lf 11342749859) (lf 10603888686) (lf 11342749859) (lf 11342749859)) (node (lf 118211393151171) (lf 8486511193479468286030) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 140748226035724) (lf 1958059) (lf 1958059)) (node (lf 3342681) (lf 1153024871048380472) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 8117459208518689669180) (lf 1597573)) (node (lf 127005875314855) (lf 927841589400289334) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 1144037459110920276) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 140750105313292) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 119857371734106) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 963870381587218478) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1022408384407977998) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 1153011674492731412) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 1144013270325116980) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 8855364995867386429492) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 1022413883442593828) (lf 15101305051) (lf 15101305051)) (node (lf 3416479) (lf 1153009475872096282) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853200020) (lf 139647037456468) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139650796044470) (lf 8486430117691059191866) (lf 139650796044470) (lf 139650796044470)) (node (lf 135805324288167) (lf 1022435875822960708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424567) (lf 6936804525309719674918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 565253) (lf 3359091) (lf 8117459209618201296958) (lf 565253)) (node (lf 7046832169) (lf 1080966175754420282) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 8855473100950141190230) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363505) (lf 1153003977508569102) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927828394321764486) (lf 100059182383111) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538930286629) (lf 113255335444526) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1022420479438716948) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577667257) (lf 8117423157731438084116) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972893717) (lf 1144014369970962486) (lf 5972893717) (lf 5972893717)) (node (lf 12416639145) (lf 8855446060660679245876) (lf 12416639145) (lf 12416639145)) (node (lf 12913288357932668993614) (lf 1022435873809694758) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162383) (lf 1153012774809681952) (lf 3162383) (lf 3162383))) (node (node (lf 855771900802187414) (lf 1080983766396960858) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1441185969645944864) (lf 8265123232001670463546) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 132506789404901) (lf 17181728862) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408193) (lf 8117396151526836600880) (lf 3408193) (lf 3408193)))) (node (node (node (lf 204805) (lf 3359103) (lf 1153042464174211142) (lf 204805)) (node (lf 3959775243) (lf 981902377114878038) (lf 3959775243) (lf 3959775243)) (node (lf 1843407) (lf 8855473106447699329120) (lf 1843407) (lf 1843407)) (node (lf 679987) (lf 6936768483318561112078) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 126450682675205) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1144031961552699438) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332377) (lf 1022435872735952918) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089211) (lf 8117288050842128351254) (lf 2089211) (lf 2089211))) (node (node (lf 50031738707979) (lf 1035930177802911802) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399648923) (lf 8855364996966898057270) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821465) (lf 846777891659677752) (lf 17248821465) (lf 17248821465)) (node (lf 3326231) (lf 846764697184600096) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 1144039658604183652) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 981897974504915022) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 792716001010696204) (lf 893003) (lf 893003)) (node (lf 3457359) (lf 8560181059691454447664) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646725) (lf 10604290094) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1080989265498603620) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 124806918242316) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 1153030365788028942) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 98965106884660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93694038668630720082395158) (lf 8412535051706494795828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765570287955624935450) (lf 1022407286104293408) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 141304358887615) (lf 7305757412386998288406) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776331) (lf 117653516222469) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 8855419040162426601526) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1022435875286089788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 7010510435711887654948) (lf 3162407) (lf 3162407))) (node (node (lf 12148088997) (lf 125354929586222) (lf 12148088997) (lf 12148088997)) (node (lf 8486430125394151096454) (lf 9371972923417646891086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 792724797103849484) (lf 2056363) (lf 2056363)) (node (lf 3490139) (lf 8117459206319666413624) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 140749837156408) (lf 548871)) (node (lf 1368103) (lf 837768497341087796) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1008923970718318676) (lf 4899528773) (lf 4899528773)) (node (lf 893029) (lf 891809487940616204) (lf 893029) (lf 893029))) (node (node (lf 1646745) (lf 100066162417718) (lf 1646745) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 819754091852234798) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698602707) (lf 124807857881100) (lf 14698602707) (lf 14698602707)) (node (lf 958517) (lf 5903633724897170210836) (lf 958517) (lf 958517))) (node (node (lf 12147957909) (lf 1008905281503756340) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957927) (lf 837768492375031860) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1022420480244023328) (lf 121510733373595) (lf 121510733373595)) (node (lf 1148555360443678910) (lf 855766398881218582) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12684894363) (lf 123154228576340) (lf 12684894363) (lf 12684894363)) (node (lf 8523341879) (lf 9371954895824997842998) (lf 8523341879) (lf 8523341879)) (node (lf 1099005867797004484) (lf 1044959920737026108) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3326247) (lf 8560118002699601379364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3260777) (lf 1153040264479834172) (lf 1204363)) (node (lf 1035927981128999046) (lf 1026920781202620470) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 1144040757645852756) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 140752253059084) (lf 16040911055) (lf 16040911055))) (node (node (lf 147335631970308) (lf 131951999451141) (lf 147335631970308) (lf 147335631970308)) (node (lf 12550840499) (lf 1080963973643681838) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 1022438071222370318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023639) (lf 792714904586289172) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 100061195714565) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 1026919677798547508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 1022438072698765348) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 8117423161029972967450) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615247) (lf 1035945571099918422) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228358193) (lf 1008908577555513402) (lf 4228358193) (lf 4228358193)) (node (lf 9076870068535266394278) (lf 140754334285892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 7010609516003201613862) (lf 3277113) (lf 3277113)))) (node (node (node (lf 122887) (lf 3252619) (lf 1153040264614051902) (lf 122887)) (node (lf 15637749927) (lf 1008919576832639054) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 17248952497) (lf 7231844330904412749838) (lf 17248952497) (lf 17248952497))) (node (node (lf 3288473615) (lf 5637521413) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 1080977167783411758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1022438071625023508) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443449529) (lf 8560181044298291658772) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805780631) (lf 102263641767994) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 837769591886659638) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 846773493613166640) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178773) (lf 8117360113933724549152) (lf 3178773) (lf 3178773))) (node (node (lf 6509830169) (lf 1026943869403299936) (lf 6509830169) (lf 6509830169)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 846754799297871884) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 846773493277622320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598041) (lf 3506559) (lf 140751984640088) (lf 598041)) (node (lf 12550758539) (lf 1144031963700510806) (lf 12550758539) (lf 12550758539)) (node (lf 15101190289) (lf 9372026978707803340900) (lf 15101190289) (lf 15101190289)) (node (lf 2007251) (lf 6936804512115580141582) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 139646903238702) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1026943867054456878) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 1022405086678351898) (lf 15101272279) (lf 15101272279)) (node (lf 208914994790460) (lf 7305658333195195957270) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10671579283) (lf 1144016568860000314) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 1026920777310175286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 1022438074040942648) (lf 827491) (lf 827491)) (node (lf 3293467) (lf 7305793446681575456800) (lf 3293467) (lf 3293467))) (node (node (lf 12013887651) (lf 1144040758250029158) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 8265105228598277226574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 738678302235164684) (lf 811083) (lf 811083)) (node (lf 3408215) (lf 990888681353740336) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 8117423179721670639676) (lf 286739)) (node (lf 56628540203047) (lf 981883685417205812) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 1026940568519524436) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 855785088431357964) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 102265185058823) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 981883680853491758) (lf 7583703087) (lf 7583703087)) (node (lf 14698569875) (lf 17181728780) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 8559982885914686996500) (lf 2007269) (lf 2007269))) (node (node (lf 10256777027746147745798) (lf 1026919680147488820) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802505339063) (lf 8412553066105004310580) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224362949183415074970) (lf 1022435873407041568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248952545) (lf 1153030366324899862) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832607387) (lf 125351037140999) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705583) (lf 8855473083357955145782) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 1022424880303865918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 1153030367264423972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3457387) (lf 1044938474623057980) (lf 1597587)) (node (lf 3288670247) (lf 927843788423544890) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 9371927891819419615318) (lf 1663171) (lf 1663171)) (node (lf 1657386792662171752) (lf 8559955861018387841038) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9961593105863934074886) (lf 139648581017726) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12282388643) (lf 963872580610506798) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 140754333843470) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 8560117993903508357140) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 1008906381149601846) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 8265105214304626065460) (lf 3825655861) (lf 3825655861)) (node (lf 69825498701903) (lf 1022413883576811558) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 1153042461221421082) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 1008926172358901850) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228259873) (lf 1144016568389894202) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 140752723689542) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7231979452087373643814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3375485) (lf 140750239809598) (lf 1171591)) (node (lf 12416589993) (lf 1144027565653999694) (lf 12416589993) (lf 12416589993)) (node (lf 13893198023) (lf 9371972930014716657754) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 6493992582353198022670) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 117656804573230) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 125351037141038) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068054) (lf 140754333892628) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 15638143161) (lf 140747421237268) (lf 15638143161) (lf 15638143161))) (node (node (lf 12416393365) (lf 981886979388424197) (lf 12416393365) (lf 12416393365)) (node (lf 11584834534455804051498) (lf 8486340043499488362550) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1585320401323098144) (lf 1022425978875985968) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293461) (lf 8117396142730743578656) (lf 3293461) (lf 3293461))) (node (node (lf 10805829777) (lf 1144037459580928096) (lf 10805829777) (lf 10805829777)) (node (lf 11953868501719538221060) (lf 8486529196882861523002) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241481) (lf 738671705165299724) (lf 15638241481) (lf 15638241481)) (node (lf 3162439) (lf 8560145030894435418160) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187975) (lf 102263641554949) (lf 1187975) (lf 1187975)) (node (lf 12685025445) (lf 1080983767940464730) (lf 12685025445) (lf 12685025445)) (node (lf 1974497) (lf 124804502028300) (lf 1974497) (lf 1974497)) (node (lf 2023635) (lf 7010609502809062080526) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 837768490630152197) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1035953265466703918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 1022421579353014298) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 8117360108436166410262) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 113258758045774) (lf 12550627475) (lf 12550627475)) (node (lf 499771) (lf 8265105215404137693238) (lf 499771) (lf 499771)) (node (lf 1876195) (lf 140754334187576) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 8560181050895361425440) (lf 3277089) (lf 3277089))) (node (node (lf 10773348921001831055364) (lf 100066161770542) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 8486484171881704013902) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 846764694902669324) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 1153049059767681072) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 882808887366418492) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1080962877219536948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 1026943867054456916) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 140749836845068) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 10604306516) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 837769590141796398) (lf 16174686377) (lf 16174686377)) (node (lf 51133264076869) (lf 1022401787338113038) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 8117288049742616723476) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615985504407) (lf 1080962874132037637) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 7896134304032744914996) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321755) (lf 140752723378208) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 140747555454998) (lf 3260675) (lf 3260675))) (node (node (lf 14832607381) (lf 131950321729620) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866527) (lf 7896134307331279798330) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563297027211302) (lf 140752723623998) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 792724800190939174) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3441009) (lf 8117450202418946539582) (lf 106501)) (node (lf 3825541157) (lf 1008908581716361274) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 8486529212276024311894) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792527921200) (lf 6493929531958414721038) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 711647915559436422) (lf 98965106622510) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6863008549520194945170) (lf 1035930175722176558) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65427317907479) (lf 1022413882368851988) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249001689) (lf 1153024868632461332) (lf 17249001689) (lf 17249001689))) (node (node (lf 5972893719) (lf 1080963975053443126) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974313) (lf 8855419039062914973748) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825364418639) (lf 1022421580158320678) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 1153011675298037792) (lf 3260685) (lf 3260685))) (node (node (lf 105014031999119) (lf 1035947767908483077) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825606689) (lf 8486466146488078221370) (lf 3825606689) (lf 3825606689)) (node (lf 13282128667113555558440) (lf 140752723837016) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522875) (lf 972868785286086694) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139271) (lf 3473789) (lf 140750642462788) (lf 139271)) (node (lf 1400875) (lf 126454441230420) (lf 1400875) (lf 1400875)) (node (lf 16040714383) (lf 8486529217773582450784) (lf 16040714383) (lf 16040714383)) (node (lf 974899) (lf 7305658328797149446158) (lf 974899) (lf 974899))) (node (node (lf 1319057) (lf 123154228576302) (lf 1319057) (lf 1319057)) (node (lf 103915996995733) (lf 1008923970718318638) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1022420479572934678) (lf 1777753) (lf 1777753)) (node (lf 1108019664322756792) (lf 1153006177068728342) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14564139161) (lf 1008908580172857402) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 8043708257722201391158) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248821469) (lf 140749300326448) (lf 17248821469) (lf 17248821469)) (node (lf 3227927) (lf 7010609512704666730528) (lf 3227927) (lf 3227927))) (node (node (lf 15100813457) (lf 1035953267681312868) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 9371981919621785370682) (lf 15369543875) (lf 15369543875)) (node (lf 8855486620552901755048) (lf 1044916484389896204) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 8560172052492199690288) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187973) (lf 126452897726469) (lf 1187973) (lf 1187973)) (node (lf 12617859236) (lf 1080987066475348064) (lf 12617859236) (lf 12617859236)) (node (lf 16175079569) (lf 124805575901196) (lf 16175079569) (lf 16175079569)) (node (lf 2056371) (lf 855762000834707470) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 98961684070405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1144040757645852718) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909840411) (lf 1044959918455324698) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884026638398) (lf 8117396137233185439766) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698373275) (lf 1080977167783411717) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 8265123229802647207990) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 1022424880169648188) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 1153042461624074272) (lf 3227941) (lf 3227941))) (node (node (lf 12148056227) (lf 117658348077102) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 8855446074954330406990) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 792723697592205324) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 855785090578890808) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 891816086621175868) (lf 1138823)) (node (lf 127005875298467) (lf 100066162016310) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 1035953265466703956) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 990896377800671244) (lf 16175194343) (lf 16175194343))) (node (node (lf 909820593553129611) (lf 123155906617440) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3691421747) (lf 981884780365135918) (lf 3691421747) (lf 3691421747)) (node (lf 64327672045589) (lf 1022413881966198798) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 6789194534027151147028) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532435) (lf 1144013270459334708) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 9371873829932193398836) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 846766896543399972) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 1153018271965249562) (lf 3514795) (lf 3514795))) (node (node (lf 120958896832666) (lf 981902372551442437) (lf 120958896832666) (lf 120958896832666)) (node (lf 1144019321196298398) (lf 8855364999165921312826) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 128108608413863) (lf 1022438074846249028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 7010591501604692099110) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1220741) (lf 3391859) (lf 891817186132803646) (lf 1220741)) (node (lf 7046897705) (lf 1144016570537721914) (lf 7046897705) (lf 7046897705)) (node (lf 1663173) (lf 9371981935014948159574) (lf 1663173) (lf 1663173)) (node (lf 16175194289) (lf 6493947546356924235790) (lf 16175194289) (lf 16175194289))) (node (node (lf 927828394254614662) (lf 100064618266670) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538930286613) (lf 963883575726948398) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 1022421578950361108) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248985305) (lf 855765299369590804) (lf 17248985305) (lf 17248985305))) (node (node (lf 3825475609) (lf 927843786745823290) (lf 3825475609) (lf 3825475609)) (node (lf 12416639129) (lf 9371954894725486215220) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 1044959919260631078) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 6789194540624220913696) (lf 3211535) (lf 3211535))) (node (node (lf 855771900802187406) (lf 1144034160575987717) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 140753059471464) (lf 15638257893) (lf 15638257893)) (node (lf 3522881) (lf 828759094768107568) (lf 3522881) (lf 3522881)))) (node (node (node (lf 204817) (lf 3383707) (lf 140750776680518) (lf 204817)) (node (lf 1400995) (lf 1008923974879150166) (lf 1400995) (lf 1400995)) (node (lf 1974479) (lf 9371981940512506298464) (lf 1974479) (lf 1974479)) (node (lf 13651122103079349665842) (lf 7231916388498450808846) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812111379) (lf 126452763508782) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1008926169741606958) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 124804636852246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056411) (lf 1153009475603660822) (lf 2056411) (lf 2056411))) (node (node (lf 1270046982567772170) (lf 1035930177937129530) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015911211163) (lf 9371873831031705026614) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 1022420481854636088) (lf 15101272225) (lf 15101272225)) (node (lf 3162395) (lf 1153024869437767712) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 1144039658134208519) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 1008919572671791182) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 140747554865164) (lf 892971) (lf 892971)) (node (lf 3375445) (lf 1153030368069730352) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253521) (lf 10603577351) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1144039660281905252) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 103360737280012) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1153040261392826382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981044251920580612) (lf 963869282075574277) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 8486322028001467220020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765561280206010400794) (lf 1022408385615937568) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153061709118619886) (lf 7969840199041750106134) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120407194820747) (lf 117656804573268) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228341815) (lf 9371927874227233570870) (lf 4228341815) (lf 4228341815)) (node (lf 107598382910851810972958756) (lf 990895278759051324) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211559) (lf 6789194542823244169252) (lf 3211559) (lf 3211559))) (node (node (lf 15369314469) (lf 126454441230382) (lf 15369314469) (lf 15369314469)) (node (lf 8486466154191170060422) (lf 8855473096552094679118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 140748628738060) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 990893079400251448) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p38205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c4331862d0c921b4412780d90842055c8eb8dc104de32446968037047247642dd8823109a1dd40f981ef0572076c1a28d43061643cc6cc838911b54766205840f1b62369c02a804301151dde4238776a3af27744f0808aa3ab19cc2f886630b9a19241378588a3a7034c04551d18532022a83cd0790771473e0ab808aa39b41f434291cb8bba1b928e4c48707920fea8e3c32b064603b40a48126a34708d40f6450b8dbe143428585f3234547168cc850f0c02123c24682632387097c01951c181ae07640438478a37f05ac844c379211146f615a82b322a546ee3db87c10ffd46e636e86ab0c4a1c028dbc0d503b11fa642487e8a36b136483251b382ae093c06c808aa3631f043db512f8f3e207641d881c8bdb17b489787b2a2570e3489551af87f216928d6c85d0f5a46ae37991a98cae0d3a8d3c8090a954696863884ea34719bc38351a186fe44aa8cfc4850a4a13e28cec853101144c62b49130a3371a5c30986f0a33317dc33c850e8b270f8c2c95073883e022a838c6e120e20d9c83982b3056a455a3afc84b0ebd465e88d806aa0e31b842ff826504ce41c23d4c8050f51465630686f0905f20bc2f651938c421bfa8c8c43722dd463e35686fea31b1a6437a51558dc219f415982b522aa14428c5c49920891c7638e8850a3131a0c391c723109e1b9a8c3d1530c0146160b59174a30709841bc8274a303217c3fb517f8c321bda8bec6210e0945ee42888530f79202e34d86f48e3f1c7c405517981da04b2896c6e1055a44b28bbc4d9097945d637082ad07260d8a8b9c6e1072e1c1a269c6b502460caa266c4d30cde13328b8c61b0d360e44379516f8c4618028b6c439086a00ca8b5c6e522d344ec8b3c6970c261bca2cbc5690b2d45962b8862707f21ac42d65163885a43ea8b0c24704821622416c5ed109e217c416515f8ae215d411147fd8e3e1ff28aec53522b61b9442787230fee2174858515b8a6a10a430c864b0c9e1bc48acd0c309f11fe642987f8a2af10f48aac43b0065454e219842f0065430e86187f8a2a30de413b514f9036218a8a6c5730aea00ca8a5c6990a6e1bc28a4c17902fa00ca8a3c631228b21444298834a28741dc41947898f12217c41951418c1a1bca89fc56f21f544f635a8123064944ee891885c8f2319f426a47218e421e4289cc3b105fd44de3c6881b9092206a89ac259050944ce1bc8360a2630f8c2cb512f907620ba896c39306c144ae151834e84f7177c2f5863304f61132894c4870d6a048c26a512784b20a3c14251258fee448e42f884ea24320ec3c7511f81ca042288ec0530441446e418872aa2330ac433f80f10649445e1e183fc8b37014c2cd8222a22b010412081dd04090bc6186834485cf0b9c33482f0a227014c1218220a2231d24887c84d0ed50596243850a82c70594004816281d303ac074867ea21b0a9c1b0510b824a1ad40935109854a0c92883c6710cfa132a7a9cf531e7e08fc7a54f53847608f47a95105807e053c04550ef8b3e106487751038ae2168430051018d220baa87fc055078e10b41fd50fd80a6097c1114f6fa1f6180436f81829ed3090c12082709ecf3d9c7b784071ed13d9e205840f1ecd43ee37082610c0143e631390f7885a1802877c05321dd43d6185839aa1e7014c122808aa1e310c430050ef844a00c41ff50ed80aa106404550eb8ae21b74355867ea1d31a4417750e7830a061c17750e585b60d12871c84d0ee9437e12090dea1c3054c0ec50df80a6077411250dd801a000c000806b07ca1c943e7c84b0f9d436e235808aa1b307442b250d784c209da86ac4230115434e86786ed21a3213c39187ad107a0d3c2f4865ea19f176c2ef865f069e433642088490f61432e03f84f0a19305ec0bf8032a103121c36f90810a2210ec1fe50c790be1eb2862d09b0de5430e38e8860a0df41bc28850c187ea00ca85cc85d10c21c8c38e884f0f5e429e3748651214d42ce1c7861b04b21bdc84d8352a15f0cbc1dd50758246133a5a1ca8118d22d0c42787230fee217461290b90a3642bc628847f216242cc83a8bfea15f1b7c29090ae96872d0c6125093854e0bba5a1c6850a361ba4372836b0c0e318c1b98b43040609dc130909317a942fe26c8548a15f05b485c850d0a1610dc24390aea17b15bc2c350bb8eae211c3a050b58d6a19fa843c6df0862143a83ad0b920ea30f434c9086a0eb41d484f8c50a0eb42e428b90750caa13e42f190b4a17314a4297852d18a22ffc61e90b78dbe05b484050b58dee0e2457a50b382b205b4628851709f541d637885e30a2e41d2858c61908521bc432a84f8a15f30f45ff86990c321bc2856c6f12157178c27c47bf8e421efa854c41d0da1429e37590a58bbe0d3a851c3d70065424e1b79092a1431b7c24384370a11427e36f9080a127424c3745097a12e1c8c42790910f5e1c74430909d8dea1bdc32585d90dcd42461a886512121426e430909990a61eba84bc7ad10ba0d4432b86f4a12b0a841a750938a363092848c353211f177c373508d8fee1fe4391871d109e2184845c6e50bb21bc2844c26106c9421e37890858c362bd2841c2ad0745420621b907f890e144283ec47f0a3213e283dc3c308261a3c1ed50798f7641de42f885ca0eb13e423f8c24a0e7143c33e8366a0e3143c837c48d091e00ca836c6af0e0d) (ReplayFast.packedGroup 6 0x22861b986870712205419783791fe9205649889330c0e4892407c06d00f6006c0018221014201e415c834503e6483c3db893b073a239c4f283851f3d1ede35191928f5b09648d0433184b24252050c5c30d4a4822001c2b90086339435480030142483c3d688db12b22c3c91983308f5b0714303868700820dcc91992350dce213c428885f10a61eb43de83bd051609cc01a8257212a2572050c1f30d52464c0218ce513ba07cc354919301411e3e135860081430dcc90786070d0e239c4b3825905420e0491740038d52010c67281f30006236c1b980a113ba0e24198920f12b10cc630d804319ca0964150834f0f661edc41d87c10f1e21a48b389d50b86482401a820705160a12050d20d0732228201ac5c30c3e1922001d009241e203c91986070ace1a1c01f80350082010c3168373246a3cdc7c68e9d1bf61b9c09c80c910ae214441d8853102a1ef42be85af081e482c14583b9066216e44128829108e201439a872d0142000c035480f83e6402490786a9244e4834473896706e60e04407522786fa07cc804920f0d520dcc8c9880f8c0e159c34388e712ce0964150834f0f5a217c4078795109e160416586ed093a266a804c1f324564022899c4850a6613ea804c6a9241a181c3438373246244cc80485c313ca237c4ae83890c3646b612c91238dce404e89191aca0130dcc0219009246648da804d20b0516483402188e712ce0e04913826b2012404a91bd0510af240ea3eec83b0fb948c61b986a9241a181c3439133246248d6912923387120e0c460523191ce259c1c09220a01315e48045133855a0984899522d8a661bc2915c6070d0e0df491585c3245a237c1b9920f24622572916c37d0c0e1aa434381f306e6489490791932443181c2b386870086259c91088e704b20a841a784270f5a217c42786ed0a261112915d22d0af2482c145837d0c0e00fc1b9868724563b42918c259054248be1a787238e461eb2916d20b05160df4303803f00860dcc3438ec524571b9c160922990b61efc1dc522792ce2794473825905420d3c30f85a52412440c3d9844f040e20ec4bc878f0c3a0a12912d1690dcd488e31f8600a3fb126c8fe522192ce239c12c82a1069e185c2f6521f856e19fa90ac69124293e7e107832f1f3d44be8979218a43b0654222521b854e0ddc1775219853e0cbc17f5217a2421eca866d0cd0cbd485601f8041054a0cec1765213845a34fa8fad1f500d5484603591f5014d483e020915184c24542906c6210e01482e02086490bea09ca904c61f0b4d1eee86387ba8fef1fdc42f88070a9133962b7868f0b9a161a0f9cce5008207cc2fe864504e5481e41d88148e53211c394806a983f01ac60f81eca40b1a0c303856705da0bac0f5836b0afa1b9c901c813109221526ccc3ad1b3148060a4808aa3ff130c0e047ef8fde138a8f9c7eb0ea7212c3a951e189de022a3bac1530ee920fe429883f0cbd36c628b915c99cb07cc8f084730cd6198c8f986d50c8a17546ad8ce50116054c19f8db11a311cae395806aa3c7072c6dcd1e30ead36c636e86e1073a0ebc6cc4ce59b72356c33a866b00a2013c029805519ca32bc6a18db109a209fc25988cea3fb47dc07f91fb8fda1d264268748a3f3146462451f7881a13928facdc10e4d47ce32286cf23e6035c6b791f51ab547ce36786450baa35bc6ad91f3011605548fac3b71a3147ce027805300a219ac33b83271ade356c6728caf1a860be413f88bea3e303740874be797ce1494293852917d52f9e5f38bf90a6230d25f3c5330a6a2f9a8f7cbed0a6e30aa5f9cc2f0a562fca5f2c52d0a5e2f92887c14b02491cce8878732a3db11dc04551eb860247a6431879d90921e728f3c68b10832124420865ea3cb1da439ec84b0e791fbe3f791e3908e1db28eac81d0f65370642687329b4f048c19349b582aa1dd606a808a83e707cc8f085f10c921dd402080431b8234b42bc8da68eeb0364331866b0da6093c14589b5011643cc2f886730cd6169c02a86830c0e198c369832d0dba1b843ba895f13ce0dbc1c191d1877245ee8bd86e68eeb37046a1858f1b6107ce8f086730cd617c433181f323aa1dd42e686490b0e1b4c2c4824f01b2010c04586e11b1a0dcc1b7820311e51dd68f085f10eea474412785d50c91478633586630ba6477e21086d0a3a307cc2fe91d104e9476e06b808aa3a347540f986e11b1a0dbc4ad895923a11dd60f9866b0cc61b4c6c68d6f07621dd28eac1f30cd61b8433189b51b1a475436a8d6f02aa0ecc68c51d586861734587c37306de2c3a4dac66b0cc61b440ab86d283e719ac33181f30daa476c4da81551a3126d68ed86630cd607cc36985d30baa475468c89b5032a36ea8edc6630cd607cc36991db1add4776399884d0ea9476e32283b71ab547660248755021d26d636f89b50dbe146423989b2936b476428b8c0e936726d44d9808a938f27144e3808a983f438c39347758c8a356a0f9c1f30d9e36e42e191d50eea307c68c91db032a36ec8ee851723b1477636f8c0ea3b7476c6dd84990322333a60fcdb90dbe307c8ed8dbb0a8e14642378c42a3b7065c667849b0886369a60fcd5b06d61b7437091db0a262ea46118c1f075e42e48b3472b8e5603fc418874ca23701ac88d87f0a3b736e46dd854723b311bc60b47758c8a07ce8ea86dd0cd6)) (q (ReplayFast.packedGroup 6 0x121c284519d8c0e45aa872c6070dd942c635190818c521bfa837c3c307fd217e389871a90a700dc908484d8dbe471213dc61d04f5212e027923e909315bc8f0484780e24672422c959238d210e36f906e8b0f15bc2c345938d3a164a41ec055210120ee29a90b0907315a491348318d6a41d240ac66f102920be02491f08eeb093c3ba48278076468a178c14905e1209612590e48af7159c2bd40fd807203f20f7c03b03dd07c601d81f083db00ec0f643d5807a0f521e8c03d07a10f3e01e83ce87a700f41e940a5806e0292051c0370145029e01b80a682230124088410f8092043a08ac0490229044e0248112821b0124086410180720402055c047015502b602380ac8163011c05840af808e02ba109c04b0425085602582148423012c10842178096085a081c039020503fe01c80fe87cf01341f343e9809a0fa21f2c04d07c90fb602683ec87d701341f545958ad21652408c85310211cb642f872c8e2f20c438b47c990621f223c1c8310f051de641887788e6f20c439b480d9062209a3a1c8310e851f5641887d48fa7211c41247c7908e1f1a3c0c8470f011d5e42387568e97211c3a547c1908e1f4a3d0c7c10f411e663e087988fc720343f1482b907620ba409c83b10711e5e42487968fc321243f047cd9092204a3dcc7b90f9920a63dc882a8feb1ee43fa47d98f721f62402c80510511e4e40287928f0b20143c2477b900a1dea38ac84d0e291f1642687c48ec321343b0471390961c4a400c84b10011df6425877c8cbf211432f472f9086197a396c83d0cbd01ae397806a8e4f1cb403547258e4e01aa38dc72500d5005638d80148e2f1c5c00a47198e32005238ac715002915f62b3857c8aff159c2bf45818ace16021e3c055078d113e02a844ea21f014488752098ae248228e4c055239142263709088a37f1b848df517d8dba45f28c9c6dd2325463e36e918ea2170144885459b8486166a920c241223945862b79160a23f00fc88f511780aa445a8bcc05122f1452e30c914aa0ff1b7c83f41658dbe0592886c6e1221943be12390ee8447014c111422580a60892114c05304510ffe02a83fe8807015420143fd80aa0ff21fdc05507f5100602a84008e071b7438147018dba1c02382c6dd0e091bfe36e86fe8e0f1b74383506d8dba41b2113c053044d143636f850c86d31b841b445118dbe1442284c6df0a11143e36f850e83d315d40f443cb8ae60f2a05dc04f017502fe02780be8b5b15c42d6412780a2049a094c051025104b6028812c8257014409540bd809e02f205bc04f016d02e602780b8821300fc084412580a204922c4c56f0b1116ae2b885aa8b5315c42d445a78ae2169a2d2c5710b490816020820487b7010c1ed43618dc20d821b1c6e106c50d96370836486cf1b841b3458b8ade162a79bc0411e6d466636f9198a2bf014c8af507b808641ea389c713002948fe05b8097247b0264300523b87fe15cc1e4867ea47319fc07b9230a46f17e413382650cfe48d6244848b006548c62fc9230a3fb04f401e91fca46317dc04f914ca45f3d7c915cff5076e3f227d4d01d0b1e3ea2913c6130b29113e22783c7878e0ff2910c6650cda1b4290dc68f0ade1624369824b1f5d483634785cd0da146be35386230ae2170c8d746db8db6482e02a84cca3c315d42fc820504e542a680383b71ef13df619f8f7c8b0f1a3c8548586a3ab046c7c651ad8d4e133c33386d4a33b0464275919c8db71a9c26686db099d467635384cd099e105436dc3c907f91b6636c86610db5462621c80b5013d425627691e0a127052c0a486d49f6719c43348faf8da21b4c0ab83449f1b13ac2664f7d867a022a79bc073004608124acc05100a60caa42ec5690c2e1a7c42e4851a33a214242ec20f0b29205633384c10da9203e42f885d22cd1ede34186070dcd02862b880a08f5f3e2c75b82c11fe9000e0218ce503e6000c90787af0cda15c43db880f241a3df49198d96901f19b48c9839c8f6f48547c6880e8f5f483c001866d0ae2010c67281f30f5e3cdc8c98f7c8f5f1a1c90780030cda15c40218ce503e60dcc3d788db11be181c91a88e7241a0e6443e47af86e6483c001866d0ae2010c67281f30f5e48343db89e512ce0e0491089dc8f6f0e246cb47af800617e4020920f06e609cc14586870086339401f837d199a34ac16083b90f7a214c42887af0dce0cc43038958844310a483e406d808209da001c04319ca07cc00187b7241e1bbc036801b00f648cc7c6921504420e740508fb3102a236c46088df0c0e1a0c1b79224902b20541b7895d041e248240ac61b102a1a6c10786f313aa217430391889f1b48cc48588b511e2181c341861b06de46b2450c375007e01043489092902b24c434188148f6f3e34036807b0036228411080a1008633943db8f7c9f3f1a848694f7d80da01ec00d82210082010c49d88e713ba27941ce8967070a159c30b869f041e3ebc7be836f04b215e48d091d50b293e367cf86a3241a00fc0208f8d072e220a804c03f00823e344754f9f807e010448e8f8d8d22486a450c6a9242a203e48e920d0732220a001c04319ca01b400d807b00060884050880f11423cde3778079057201ec1a2839d0d0e0dcc9198815065e3fea450c079057201ec1a288a09bf71d7c0af48a18d0e0dcc45088db1176237c30383872449) (q (ReplayFast.packedGroup 6 0x43e2a0fd077233550760c0933ea8370e1c37954198de617941a74361855a0d82a0bc621231d50562df86d6a8270f8c8a5853710ca1f7422554118a2e47c43fe88590dd51eee3dd83b8a81f1b74357940d854a19faa05c5af051618c2a04c67105d1501e10182709023204441a540582aa500e06b81d8a80341dc37953ff8556041417553fd84f209d40fb826300654fee33786d6a7f31aa419d9108a7ef1a1c1b886e6a7eb05ac93053f38b1e41aa9f8c15109e14fbe0bb93ed890e4a729f5c51b27d31a143724b43968631729f3c127073204a29f2c5d50006022a9f1c4790b86100235dc0ef01e21b0c35d867ea7c30a0c10853df858207b29eec1490d9e1b1c35e85a706224f6e09493d981e203bc33f474587ca1f643a253d7819e06ac05b53d58296130c09353d3a582175a9e8c2a9055e0d129e7c2b304ca0d9a9e6c407078203fc9e5d3a1079d4f262c78212a78f07e42c453c58b1e084c1f587d90f0d4f0e06480370092037439553c185be04229dfc7d90eb94ef63128706a7771c9c3c98294a7730e241c0838516a54e069c08772a76f27cc29589f6a4df108c2108089010e49ba9dacfdf089239929d9c4211fc94ec614d93af8112021427852ff810a4bfa9d6c10d001e08429d5d3a101fd4ea614d824f04a21b629d3c24f05354e960b69086a747106420053a18f721d429cfd39f0a4a14ac560539f95aa149c55f539d8be648729cdc5f30bea487413a539981461cc439e80aaa72f02240408478a72b16c41e8539385364e461248276a71f065413a51478c0a451a9c6c40b0e514e2e06c84792713022414d53878c0a1a1c9c2c3730dcd4e0e15293348f231ad4091879109a50ca611b803b009204d48cb4321865219c4190472f903a1cba9c0c77d04254dfe3a58740a6fb13c422e83faa6f703cc33f537981a6115405d537781ba03fa9bac1e104094dce2a884f08e9f160c102473980ce018c03481ed0ef61d3c39c9371a6b603f29b7c68f0b114db625684f0a6d70c4c184867ea6d31dec39c53678e6a028a9b2c58507b54d8e06f80fea6c3025c05d535f8eaa4d763a480fea6b70024051535981ba03fc3a38753105d4d5e10a877d0ee54d563bd874ea6a70be40ed8214a69f023c9a753519b821cfa984c0fd2612043a9a7c0ad26921cfa9a6c0e302c2043c3ab8762a6971d549a4cdc1014546ae83b90c723554d1e33d866d064d4d16329865b26871bcc9a0d09b069d4cfe21b8510a18348d498c84cb023e430299ec26124c20de415382b3267709d413b9339849208128a3d1470dc94cde14f832f058d4cd63548322a6671a1428d86e8a6630354870532f8e821d5c0875073808641ca608d32f1832145c608532f8a361464622532d890e133a995c52915a94ca62ec86f2a19b43341985327861e0c2c904532581c60432991c09301594c8624c80fea63f1dec393531d8e4e20142dd531b8d3e434a98cd235099d4c5e33893158cfa133a837c41320dd4c4e0ed81eca6231a0c8b5530f88fa129a986c14702554c2e07e93098e921d52983c79705914c1614f92b8a60708e48cb530185420db41a852ff80fe0a6a97dd19725f54bf68f984e0a5f71fc427052df8d524b7a97cc0ed024d42ae32a90aa86030cbc14f8300a5ef0cec97352f584c20de41b052f390ce2164978c6f70dea176432586e4a5df0dbc84852df8d224b7a976c6270d620fe42d252eb86e20cc2974c61b0ded4b9e1529100a5cb2164971c6850dd14b861578222a5bf0cec36a52dd8bbe1bb296dc2a506760ba296cc0c9014d4b5e23f84faa5ab080c17752d387464ada968c37722194ade1bb92b6a15f0dcc85752cf84920a6a966c35d0cfd4b2e8b68600a4af1a4c92b52c98dca44ec37a52c78d6219fa962c6932179179e2f384f8a5871a8c38152c18d4a16b295fc29f0d0e4ae2957c2a3255d30f634f86a118794af60a28124a577080c2c452b98ad21a7c42052b7854e0d8a95ac5af0b4d4ace34386e8a5631cb4427517788fa45da957c29f16254ab62ff8274a5570a8c1a852a9829604aa953c245044d4a9615382eaa4c30de493052a3828e0492950c2030b154a7e0bb9070a53b10c4288529b854e19fa94cc68509b21ba4428854aa52f218438e86e4a52b181c34186e4a5270984886529188fe4a12947c153011548fe218923ea51b1a1c846528b8d56189437f508da11a13e42ee85e30dca44ec37852898d1a2102942c6850a32473484684f910c24a12943c809100e1c7483b908aa15b41dc85652858bc61bc293fc7fd09f545868b0927f22394a0e89d86e6a5031f8c42c527f83ba162293ec2a106e249e293dc3c307f5490e9218858a4f31b9c93bd1a506a149d6123911ca4e7079488e527181da442a937c6d10d220d12936c3cf0f7201aa935c5cf0b0d49a61ec90bca4cf025405b526582920492931c2530bad49861308366a34f145c26c91cd234d497e1bb8366a4bb093c1a247fb89721fa43fd525b84661ca292cc095017d42a68548feca4af080c17452559e1212cc8235253a24a1bb28e6c7f90e3a4732928c7150e7d493e08887530e35493604a80b8a4971a8c37f5249a24a1ba2923c0d301794916314918ea4871c7c2a450bf8a3642fa91fc51f0a11489e12885d6a42311fc8f8c42909f147860178124a38f03b409251c5899a132c2458124a347) (ReplayFast.packedGroup 6 0x1c248be54ff882e0feaa7ec0dd299153ee0d894e4861f03940db8126860b0c3c182867ea1db093487648b18d5e1c0a457c8b1115e022aa7cc6290e094e36026938ca9ef0064010808aa9eb078415b54f3802e007c04542e185c20b4433f53719b824dc2167c07f01020c1416783448b2f20fc40c8596a4db01341e0926ca9e30b4410242e382120b4c171867ea0df0f0c83783fb29df189c2d354ed82724d8a9b2c41f26c953ae14180aa8e5700e439554e98782163c1f354e7836a499aa72c14b25f1538e22884570c0153863148706a9bf0db41c08330a9bb0e6488e50798d360e1c19790790de5536e259810ea6d302949b49312a9b3037c16080fca9af00c41fb82228b07160c88a54d5810a02241ed802f0211534e01d81370092104498151fb81be04f424c80ff23f6137aa68c0ed221d533e01580baa197020c86554cd845a076c0f854cb84a6092c2c4535982624d62a64c1cb222203fa86ac0d921a9531e04980aaa98b3da41114d49a98a35241db8d5ea98b0ecc1da8d44a98702548a654c186765162a5ec05100a64d1a3fbc47f0fed52eea5d94bca97f2e1c1bf8bcca97b28fc1bf8a2ca9770e0c1c38a1aa9730e0c1c38b4aa96f0144076914d02d20492a5aca0707062862a59d0770de952c62fc8277267209d2a57ccb1027a343aa56c423244d52ae15f813b01f952a6098949f81ba0432909d49f242634a2a53c2c3262552960a081391989528e06494a18122028a99cc56f0aea4ce2a4fc2390466346aa4ec03d0076348260fc1db183d4dc63a49370a93700e401e8cc0a933034414d549785be5162a42c0550bf215c42b9841507fe09dc13a804104960364a319485011552563ac810ea927191493151fd81be47f28f9c10f23e6137aa48c0c90122028c399c733039551662b7857528b1523e8638794a91b11541fe548b8af2342aa44c133021d521e026804919b552160a494838cda19e426754818ade15d41268204a8ff369424d8db6a8fb342c24d8d0ea8f71494a3cc48509f551de2b7857307b551d603b808101b22122a39c56f0ae2498c9139450a8e333fc2c78d0ca8df42641a7512f8d3e0e1442e820f225d51b62d88dbea8d734a466582c11ad551a620d83daa8cf15bc2b88c23185216c46134d6790c242641a84d5583560c926a9cd6b076e3552688cd111ace0edc6a9546382ae022ca2ec24f28b7092c13951df8cda199421191de82ff14dc523417b82fe05ec8a65459849608128f7c6ef17ce47baa28cd171ada0edc6ac4cdf9b5636cc2598cdea797090c11152bb84a60d1288dc56f0ae2021c04285d69cf3108c3228cad81b211e24c7c17502e200ca486c62920d923ee34992ba90e714cc2948bb28d8b2ec42968bbc800b01240028e3c8b47446c26f45a183ca0ada080d0bd2229016e0a584c3025100162d186910096396400283111cda168c0268e7d223e38c402d8e7f20f61a3c3618e7b222a2434742405ba23e38c40258e59000a0c4473685a30202126c02d8e7a8203012c72c88fb0582394c347911480b7168c026907b1cf900162d1804d1cfa001483d8e7a800b39e47188cad009a39f42d084c31cfe3a0c25685a30096396424d8873000a23ec02d898f0aee4454729857905823a143628e6c80b701442a28e4d028e035c04590f3048239b41608e52800b126c003800500b2016c15c93cb020139e62d18691223d32be1e183da995b013420a8e7c931f001c02c805b09be0f4c3e4c7c90fe116862d1804b1cb2013473e90ef1d0a32b473f898f010e0224094802d01ca1684112498f995a39fc0268e7d009639648778e85131e5174094498f8b46013473e802f005a03941ff85a19c62013473e804b1cb21684330869120f61a3ca288e7b1ca6126c2bc898e995b013473e804b1cb243bc74285a3029604a4072869120f61b1c3478e311cf639b488a890d9ca60b042bc890c8b47012c72c804d1cfa32bc6568e790296130c20b9459025200bc9ec85a307fd5166028831f06320c44369859f247539e6a2c8e4d009639640268e7d28b651540258e59009a39f46578cad1cf200bc01680ef044a519404483fe9cf3051c0258e59009a39f46578cad02520494a3281ad03ca39e41128243048a39941d58e6ca8b7012ca2d8e58a8b3013473e8caf195a518ca329459009a39f402594551cb1519626384c90cfd518e0258e5928c6013473e831903ca5154112546384860914a30ce65076e39b2a2fc76b0e9203f2a2cc04b1cb2013473e945b21de5164a2ec1490db1516e18f83110da9516609490ef005a1b64a2bc245044951562cf85a30da1447e0a2911e9f2b0a0c7ca5453848609442d55451840a445412685a6a4eb16b493a85a4a89f0f5c2c5544d8d721b0433f544b82ee41c62909070a89327cc29789faa88f014402781c2a88306048aa9440a88b50fc1b35443886214742865441830250fc1b451558cfa4552a1fc5ff04ca099c421543d890a1402a1dc39520d94a1623f8535250950e634d86f2a86f10c42845435805a0812a19c6a90649423634c8485211950c628087fd10ce452aa17d2830de1423628b908c8b2715a42c9542d828e049aa15c6e5285344948f854278c5245ca3fbc7f723e11cb614f86a10e5950960a4812aa847215c409862ea2ab144421e9154a8430fe435884caa45b1a6491650f98ae2)))) (q (q (ReplayFast.packedGroup 6 0xd9a851c69321453aee24e8ebaac3319bc28856178ad21a7c1079592ac2b204c31956138d4e133ab08c41d07b5583e3088630ac1b16fcb05c6a50b4d428e85e90a30b1158260a88108ac0f17cc28856058296049ab01c47f09fd5806028804f038157fe2988c40abfb280c1c28a2c86c30d842fa906cabf70eb474955f982d657da851c1fb214557de156839306d150e61c39438a2b348b4242853322b11e7e17f828522421e7aafac207050950263309408abe705240934b47968e0e0c1bf8b6a968f2ebc1c38b46a88b0604a2255f181ca049aaf7c1d1033d57b634d9077218e1bcc2f291a0abd71edc42790c720ee1a0c303927906a6195c2f286f2abd3181c341857ca2af10c428642ab8cfa0aac8ab8510abcf147caf255658c225592af2d5df131e578e843850d091e578621e8032abbf123421d8508abbb10c422255db886243eaaecc261054e09dc0fb8261230609dc124829b008201bcad4956aabaf07dc0f455d587460e74ae9c16b2ba30a9c93050db88e2436aae7c26104e157361b782590f6e46948d055cb86de1b9c42790c707061a6c8d085e523d9513e42785e5289d57261308360ab8f185c2d89564ab8b147c94f55c3890e48fa941d2ff053604240eb81a2a3db4a0c379447588ea47b2ae0d3f7234a4baaadfc7170eca0582adec2ad24c1165e2b48596a7cb174c9f255af8bf656ba94bc605252d470e30291c2aaeb04e4aba53e388424f8a3e4c40d0f91548e09e9522a4db101c9365369845a4da2171c14f05c5532609c94c8a6fb10549be54118a4e50429e2c40b27894f762b893dca533146c94c52378dc248da91dc0552475431634d90c48f770db43dd410586f60412ab2c6052ac95436071950cab77150ca7e55b98266072a362c8730d894f0e09993c2a8271864a0953458bc24d128d3c525234d56c631295b0a8731834a1c557f882255fa8edc05123b5536609d94d8ab6f032c05154e9881e53a2837c41320dd536e09b94daa94f08b4a5355b5827203fa9a7c0c3269d4f2611993c8a7bf08dc9ef51cd8a324732acac14b2b29561620c9584ab030934ac04599883216623a7c24d0e9d56ce219954ca9e3092ca78430f828a0c3aa90c2472a414c4e1169312a783053c9e0538386764e0a2c9c6150b2520e634b8838905f04c4417536181a24d82002c047000932be2098cae921b0e6448653bd883a51da950c6ab277949ee34992a0a483104c93d444f882a113a895c1dd2481445e2099116a18b0e34862912aab631aac93a55af81ea02740c155ad86da0a3c3dd55ab86e60a3c9149386a52f4a5ca1c556f855655baad4d153237a05bc1b351c3a50650e22c3c5870c0a306a2c3d5ab174e0de413085d91312261c30395a9182e2c942c3918306e63074145907916ca44b452945878e12161a0b8c56f08622134222860102e205d41eb91c28f770e043dd94deab57566460e87092b52566460e8607182e26244c385878c421a8c2e6868f2a0a161c369921b05323df2ad4c37b1312261c3038105182d569e8d8885b0dd155b6351956cab4b073c0e6808aa89f431c1a741058d26080c13b944f04c6097c01982ab020a0bbaad1c4310a421432accd5991599568686186f8ab3f17642ef9342ab3b1acc2d655998c360e2412c836f2356213c3db8c172b32192c32b86970d321ba41a78c19180e144c8d885bf25da21a45ef86f70a6a3034acdc431234556661b783890c3609648d5884f0f6e305c37988612132537c1a78b250ca21b9c3028c1b2b2f173447d51cf849e473aacac4c50251564e41f879b05fd56462c483daab1f06c4933558d8d6216aaac5c2330af256260ed81eea47b034405d93612479561e35285a4ab0b167c1fe558389ce1332ac0c58504094c8606f813d264155fe0a184e4aafb00f43e38729000e0f3aabdc0d124cd55e62fa85ff08b14f8e03f84eb27c555de6e09514aaeb1274a6447718ef61dc2ab9c6a709a955c606980baa1ab094486a409b813a026c30045998b32114c1fe556f855200ca87bc62321ed476e0a391da8f931f241e7556d8e12464a94dc6e1253555ae93090fb2ad305cc0b7914caacf03444255145a28a18caab2c28f0c61558e333866f0da9205626686a7102a132aab0c5730ae219e433684cb2abf10541fe555d94ce293c2988a70aab703143a08389015d42ee99180e32175556639e8753015a0024086555790d21bdaaaac1f903d1554e42b92070b015546067924caa9f18149fb554d84c6027a8c5d18b1d7d552e0b0875f0e8d527e06e949ea6ef04c49bb554982920c3409255478ea21fd427255459b825282aa1c741298d4dee1fd94ef07fd03d607a937aaa2b023ca8a4e038186380aaa0c01303dd54fe0ed8210aa7b1084045553b882e022aa9cc7252a6f3704a5155358d7a1b1c07455338ed6072aa98c41508aa0feaa97d1972a5b1fc4271552b8fb201aaa94d1970ede072aa93c6bf0d6e4f62a92d3bf07d142ee85d810caa4713849ae87ec8f931f2426f55218b3e0892a2fd45f0395547e20f83daaa3b42f4102551b8042006420d91daaa33023c0515517884213c2a8ac0c30145544e20e84f0a9fb04e4a7e55118d5a5382a87c4f514d1543609991e3021d542e129808aa93f04c49af949eaa1309141a252f9834a4be2a83c08f018602b2a82c5cd0c91540e9ec8126aa03) (q (ReplayFast.packedGroup 6 0x1ba442790c7247a1a14385834b18aa14641de8b4506e61ba442a9151055a148c13083792306498413b824902de4a0a8a8c79717264cdc0f59150877b0d2c3858c552baa2f641de86850a320dbc374884f150a431c8c0847f2d8e5942aeac70b069627ac1bb95d8a47b2f64415d4df15f10ef61c08af8869b1a9c34882a7246e497a155c2a905550d2e1a596452be90d2e1a583bd069a0e04385882b085254ba415c70b069a0ef41c08ae486970ef41a683810d0a18141b786e7109e4604385882b069657f4572482babea57541a6837d03a21c2c1de836f0d0a1814373884f2302431c1c096c910560564b2a8ae515ba5724a97482b86aa197415096c0869b1a1430283bd06de1b9c42790c710aa1f84385834d0bd6109c1a783530cba0a840ac882b2cc22ce2415c605077a0dbc34286e72bea0d3442790c70bd65b1c1a9434dabea1a1430283bd06de1b9c42a87970fc21c2c415825704b25b2cb668159069a07443428a9515ca148c28c847f08ba59240cd85fb0be617dc07c911f059606ec0f5923d04e55b36342836f0dce213c863918124f24c0432e96c1ad822ce2b65c2590d0a1814373884f23025b26572851908fe13fcb63c1592bdd5b0628c84fe90570dbc30286e7109e431cb5b8857069e0d4c41582a102b2184454a95ef8a460decaf755d5877a1c2cb6086850c0a0ef41b786e7109e431c42a87e10e1657542f58427069e0d4c8d0865d02b22dfcb30c5192c9157561de836f0d0a1814373884f218e5adc42b870b2d8e0964aea9661069a1a1438583bd06de181437388550f2e57d40e8884f218e59840ac8a9515520cbc29182c901f2066aaeac3bd0e161a14302836f0dce215c4279181218e5adcb63825915ca5754afe56c786de18148d0882b0c222aa2b62c6270b495b0e1bd9256ad830dfc1c08aa8ad7f55bc33f56bd82825242b5dc6852d7311f489b56b78bd2196c1a756b58b5e5ac2b30d66126022c0a7cfc47d1f3d57d638583bd2bea5ace1c08a02abeb57d430283bd0e16280cae08a18abeb5acc3428605077a0dbc373885722420d1c38583a114064e0c12c828f0c2257d2b59c70b077a0dbc34286050dce213c51690c7234209645015639a66e0ee40f5828b04e557560ac9638877b5754b2283bd0e1628faaeac3bd0e1657545e256658b5e5992aeac3bd0e16146434286052ba957262988220877b57241de56b18d521a4419d86d6accb0cb436b4fbdacca3ef2b57c57907a1591e28c92d6ab931c2cae4560396fe0e1457255fd8a32580aae4c37d06f246fcae495fca7f7199c9fd525f854e497a1dec70b077a1a1430296472bab1b9442b88132d4a2aea1dec3bd0d0a1814b2386e510ae204c38595d4ad570604afb55d58c0a5a04b528ae4877b1c2cb558abb077a5aac34286052c8e1b9442791810e160ab493081592c6a54be22e8ac8a5ab1034a9743bdad561c2c55d95d52d561a1430296470dca216c3df96af07720ef409f96af0d0a1814372884f23021c2c29f837925aa0cbc291845d16be386ca489634ad5f1c2c1b992d58d0a1814372884f230221543f0885710264b52aead6ab0e160a2c8c18abaa5ab575423f815909fe58d421385e325a9575684495d515295ab630296a8ad57181434296472d531b94b53c85710265a9614786110c655a8eaea9292ad4319a433886d6ac8f1c2c34285130a32591cb518611051e1814b5056a38c220a3c3028bc52d3e270c1b583732bb22ce2b23cae52d02591ca2156a1ad3e0dacb0d896712d21622b4fd1450dcd5a7630e882aad3705b42855699865e0b222d6c05300aa16b2b4bc5ff04e55a5610887838f061d623b8c77103e15a4e0448222ad234abc95c568f8eaa1d840af563588fe58d29ddc0cd27755a061bc9680ad1b05dcae85665acca3f2ab45c3792b895a260ee8326ad0f0774111568586ee5712aecd6332bb15a0e28f817702c95a0628f961b82ee586ab3fc0ad23cb47940e5567d8ed2072ab3dd30b021959e606f80fcacef2f3c47d8b10a8bf037c09c945ea22344440e55675807200f425456498a4611142b183cd2c92066ab39caab155e4bb455b52d58a46117422283cd0c6612a414580f923064b541bd8b0486c30e541b045898a465774238846b247e5794aef83db0cce097c0fc82730b12094414d567188d6577c1ed51378ad244dab37c7850e3159b621b850cacd700bc018921eacd30a3c30894df2c2a1eca96dc69125b5599e07c84a6accb0eb47a35663870209641a9566186fe4aaab2fc7170eb159763dd8af8acb746ec1a95659890e19fab2bc37b040609e2b2ac1230379594e15880328b571acc2d5565189fe17ac1a9564f8c1e18bab26c5eb06a9592e0ac8164ac9303e4254564782da28fa408c8110c5d59160b69442ac87095c8d051378d3a21022cac285226e165295ad12110260a143188207256958ceb1b9632ac83148caf7563f8b5e23eaaebc2a92bad58f631286ab0b4d58ee0738108ac730dec2918563033d58de1bd81d5020e587ab1ac42909fd58ce2fa827700da07f486d55d784be575ab18c5ff04ed58be0208278ac5b11ac1ed562b805e060ab14c0f503054b562b1961e8d271a4c96a4f61876a0e9c7b0562783ee09dab12c2df04f1588e0769548ac430ab497a561f8a46068a949c375252558763078632ac37421c286867d0bfe) (ReplayFast.packedGroup 6 0x4e941be8bd52c822f5cbcc96b516221a1c372929710ae2d3c409960f2b56139c2d7832d27f620c2b5acab7274a0df45ea964117ae5e64bce86e5252e215c5a788132c1e139cb5a53a5a74a2adabcfd76517555e763428baaaecb1464b93d5c317814e96b208bd707122f5414797990d4e139c5d58685274a199c2438bc10a32451cb6d85af169e1b5c09193f9065a56ac58853a58d0a59045eb8bd52f3220c45a792970a324e945e056418dde1ab4b2087032e4e0d2c5d55727ac822f543028bc90d5a53845ce979d109e46045d596cf17821484b935641956e2f54bcc828f2c8206ccbb28bc90c0a18cc41a871d2f395d96356870b09ce4204bb2564197aa5e7cb208bc8af4b108c9315641ab862f0455b96410a322eaabd1c32f2b55590630297a10dd60dacb2057a18c0a5a9abcfcab717aa1814b5386052f3b4fac5d5579b8a26145c0b28bc0af335e645ea8611156d5e6655b861b2f2f55b45eb579582da2f02bc9c1cf01155e4630d8ab6af1f1a8c3834c1f845a307a9d6c7570f024eb2bc6c08f01555e2e09581250d4e4f62bc4c6c7098219fabc3cfe51d52126c7ec4493875e3fea070c0e10926532295bd2b725e95e16242853123e15e0e40987b2af030374395508f86de423abbfc48521a1423e84c871d211e46829c0c22d27015abe20796aea1e31b7c878508d8a5242329d2c51f27494b1e36f92c6abeb17e4afa54f183c253c2bbed6f301a2070217fc2a305fe1eb2bbdc6ff0cde14222f6c2590bda1eb2b66c6ab2d99176e2ed93f6aef30e6c38151a38892290a1e3d1a321420f1abbbc38b14015d0eb1786df0a425d0abbad1a50f595dce305862eaee3024c9a651078dba1ab433f84d5220e052c9ec81248e33201438c576f8e1a505abb6d1812d9d5dae0989308aed305b40dd530981ba4c22bb3c259069d5cfe0b6973eaecb1ab426684152dcd49de1b792770dd15d5e3589756aec7304c2948c1a858f0db4163576184be4472a05c52f0a994b2e31192caa3e704dc8f9430380960124181540791f6502ca03575f879a1602baec5f308895d06ba087b0acbf04dcb2f575b8a5e45fa861c159033d1be637c853521855d662088728a703076c9c081f0aeaf0fe426a5755a2ce2d0a37cc6190a6a1be2b7dc2a3071a5bea8c5d18b20915d4e13486008e5f039cb0445a98c3e16a22d2c5690e5e21721f9c3f30b495d4651792ed14755d3e0a28128ae235c448c7574dab3e47b2ba3c47f2e8d5d2e12c9748a58f15c4963573980425ce2b0cc4372c324202ba4c34f234a1bb2ba3c5190bc120fe08480850409178641f85db0bc24d143725745ab822cfaba1d71f02e1470e30691c2ae831e5c163573f8a42067ab9ec6050dc95cee222841b08f15ce60388108ae6f093c88252b18ace4ac494a573587ea0f2a983d30710a94b1e24392c685ff083c3d8879d05fd179e42a884f108246042f35733a276452a96ed0990e3a4b741a7573182da59b2b97c14902515b6e3069296a65305b499449ad935a26bc30396daae5b58fc42e53298d620fe4a1094d109a920fe41f884110c2215499456c58d665b12b95c2a105955ca6a4782caa6870e3c30d825926855c9eb8485f323455a76214969cae4b42840c4909ea803186ca0054378a4250dab91c67d2ca610ec288572190aa1f842535329a6521b92af0d5df2bc21422a0cd077218e50620bac175087a1442b8fc5f504e95c762998a5ea3971fe438e91cb2bf9577629095dcab4f0dc4ad3571b855a05dc93050758d6a121c83a5653855e594ab86d70d231e05b4b885719818a072ab8bc383212d5c568d185f3231d5c4eb6f918f06b65c462f9907eae1f1ab433f570d87365b7a16ac2d50cfd5a6e1cc969aae1714240c785108a1f17fc28742ef808200fc17757098d5a1c1aaf8c1452be15c1e1fc86b10c4e49d2b82c3892ded5c0e0c381c0ae030dbc1b98b0ca0ab3b2c832849b20a95bfea6f8aeca56f4adc93056fd8a6a4842b7dd59f2b955be62999290adef186c37952098d6648220bfc17f14bd5bc630d96f0adeb183430291eca68b500442750c3a18647c22f4c5e90cbe21048d88863283117a62f49344851302a414456e3adc62f341c48ab2ade707040de809501755bc630c8ac2ab4f569c19856ef94f229a429a8a46addb409c80c849b1d6d5bae20c84ccadd3199c26a56e7899e133424483fcadcb3ddc80183b71fd15b8e1c1838115d95b86218852123455b7e3568702a713020c9c456dd8d5e0e64381470187321abc38056db820a310ab6cc6ad22e55b5e0b695a2adab010c22256d386f60a9c130956b04ee07dcad4506d873241b2b3dc0dd026259eab68c15503b15b3e28a96b686730a94083833905d55b3631285a4ac1f0a3cb07565facbe043a8ecc71502624762b65c0430082162ab64c1c503315b061cb91bead6f149c908434b8e1e0d2ab30c14f0211595e090848b01ed595659c9649a9be2b926d3c6b51b4d58b6374879910b557de33a867921ed57d633682ad072657dc0be895902f2453295bc16b074544b61308379225a29c22c4c8fb0c86595a1dec16b256d0d2e1a5870b0b120ef2aecd62d088916264f489eb0b1143461b7837f05461a8486790d10dcd575686396b6a5070aac91ec5f70cfd3e7e15186851f3d45460c095a2877b0d2c385868518aa14641de8b4506e6))) (q (ReplayFast.packedGroup 6 0x35846a583b71a11606e1a58710b033189c1fc959c8b8b108423c43f38b8a0fcac0bc5f50c91474e21091d2b02b18148ae5813a24a4ccac07c16b301d56ae1c495aab02316fc9b7580f87260ab41308368b01b4c1c376580b86de1baac04c2dd068942d6b2990b4b00b1a8c38586feafeb174c2ea808aa83f507c4ab845d12825fd44489805129a14c4b228952b00f0f8c82e5805a83e139c4ab57f5a83e255c2a8855d20d22244b2297f512a5600e10788c2b0035ff423c557380aa0144ab9541f80aa0144a0f8953300255ce2439572b00314fcbfc57ff8d5a121cbf6514f886e453aa0fc055009e507c294852712d22504bfec629085a1162a0fc51700aa013c26b97fd128210b422c85490c52189c403941f12d15ff628b84d70a9210a402a80511012201c3fc907723e2467c41d847b129a25a435684d4aff7466c08a541fa83e0452bfcc07500e213c2bfbc9570a36251a355c6250d5616b2bfac519128d578eaef90c92bc55fce2e19586a1db010487657f1882e016c261802f07f55fbe34d838724315fb6028805509a95fae532852d14ed5fa61019226a4a349440565071adae41c2bf3c5212e61458634785bf22c141c651e88ab115205dc1bc9070afcb05dc28f966cacff12bc2598f16aa77023cb3f52bd826e4d3289cc3b5075e405240fc2f904291e8607292bc8e430154a9d46158c3a0a8c1bf86a1041e185440c881f21321c843d087ad227244d2bf1c5ff2da946d628d91b4afc341fc2f99708a653121c99457df890a44dabeec29f0d1a0cbcac942858c2e0a12bedc61b22454b1e19181b3064d453e3148458887b44a4963907f087a5c8a41cd167229e20e2becc41507fd5afe15086872e91185634e8614abab1a4436f85f7087a5afa91ec6df247a1442941c6910dbe121c356928320fd17a623e86990bd1572e33786fe85ff1a7c17f528988fe4a22144c28908b120b621c80b508b11c8e3738857109e5754bca465b8ace181c41687b686ab1c8c1aa46538cb21934329865b21a54d0634195caa247448cbec865126815f66379864b22455d0630286e6a42f1ff443387ff23625eaa142c38b0f5a083c90b828485670a8497583710d0e5d02132c2b304ca0da2898c3d70889185630a9130afaf0e14ad553118c0e4c42b2cc6df2cb15f5607c82ca8cab197432a864f06de5d361c1944fab3e5d34a2786e6afa71a44020803f05d95f460b5925e97e72f9c5f957cf946a149451951618d5618948b057cd8b7a45868b085a6af974694bb357c994465b3c50e57c78096307abe2c37b04f1140632e850086bf0d7ca1f52758c3e49d2be1c6072d515f061b78baeaf7f3f642bc8f82af7b090c14d5551834e5542bddc34b0dfd44a683a9129082e20f2bdcd70513f15ede28c9294af6b0dbc1c19224af670dbc1c191ecaf6314bc5cc57af95aa14dc56050ada30242b2969c15925a5143e28f850eaf5b186430d8aaa8a1f05dc287925e90170e1c40557ab870646a2bd4c61b07121bdabd3d13b0ded5e7e30393eaa61f1364987579d871e1bdabcdc3872f33459c08a57978a3241f43fe92f2a3531bdc37a85e523515e5612c969caf27088428c92528e1b1c348c9572788fa5c9abc8c16d25394c2e06e813126155d9629a917eae4f136425147a78ef21e9aaf5c3832bd55be634c96f8ad6b183437b56a988fe1464a15568fa7d659de42890beace316c4bb956418c060dbcb5387b6ac5311fc28a85272855568634d96faaa170604ae855058c0a4faaa0dc8510dd1472e28c91caa5af58ccb69526b87ea13526fdcdfb0e8d46ce1c1836f0de644ec99946f18c3214d437851338a6656848994bd78d1e18843518baa97ab14848504bcf8c0a5a9251dc51d2bba0414b384115822a28ea5e4c41707fd2f0621b8508976f1a9c36b4bab8b9a5414906926b23661b4a4afc09b2c51134e211950a822b04545db84d31792257c5eb852d0d322f545d5847d0d0a4a4426c8bc1179e1f7c2518f11879a57725eac4d31792146c5d54bcf89a62f244af8bd7022a2edc34c852d20ee5e443784ab782da4cfa4afc95f2ada2f52269c4d317aa257e55b8bab12be5b5c5e0495f8d0a181428c96a889a75e5c08a8bb70d322eacb2296f91781045608a8bcf09a62f2435384e712be1c3c90641159756134c5e497650c0e4b5c5eb811522ba5c9a269c11509a62f5ca0d8f11109e460483b883b2dc22f02788cf111755506ebcd85172f293c4628d933327d64a543028bcf17aa17341b99676973b145c94a4115973a045485b8bc0969f14a4948411597560454bcc941b1e222f245a783872749506e22e8b9ca5af5dbcb204f1197ae134eab69640822b2e744868bd709a611745e4837d02460bccbcc84ad283642845e085290dee21843fc8bab0a2a11fc96b8f1109f2038c215968f0229506e5ce8bab121a2f5c269845d17920df4bcc93a50a422f029d2c52916231bdc8e6886092bf2c445ea44d3824625744af93a50f22134c1fa82b1055e506a9d2c1230d6a25744af93a5048a086489e867d056213541fa941b806602d40b481c2a74b257c4ae812304460abca0d84cd2d6a13a49d256b58d6a048c157832502ae25744af81c1016613a4045541b8d6a048c192895f12ba0fbc9d281c101663df29d2c6b502460c940a997929623181458852978d36506a588d79f156e) (q (ReplayFast.packedGroup 6 0x14fc6da840d027a126caa38102997b33dca2c82db008215c465e981d1b160dbcc1885b113ce522c08a4cbd99ee0104a2c82db0496519c16f85f913d6522c5ec834306de09d465e8d4b81b254f267bcd7d292611a4a62818f032e1c44366853f1a96368c6da8cf723fa332aa62d4930e2217dc2b785732bb151f6a3e8cb0a97b36fc6d285791a55524ea498571057615d4127822508d215bc6df8da51a5635042bc8c65171a083c579549388d215bc6df8da51a5635642bc8c67051e2bca0bec17902fa4532234c56f0ae211a4bd24d7d8bf209da65ecd7d1aee126c65e4ce9a3fa33a2a45c5f90cf653129f2cc27041e2daa234c46f08d14b462b785710846524a8a4c1af21c144be15d85f90cf615d42b988e7155223a41bf8abb22920da2234d2d1225e23a45698aed11ce1b2c367846927ca2b72968c6cb0d9e0aec5c3893d12762dac23493e516e944be96886cb0d9e15c415d857504a608942d7839d074644bc6a0820f13ce27946138469187e4f9626c8db688d31b3c2b785710846520c93181492fea11a4ab0512f857617e42b897d1225d4b469f2948b0d960aec2fc92d12772365aa45d3e50d960aec2fc8aa925a22aec1bf8d96a7cb15cc2b7951f0d961b3c2b882bb0aea094c11285af0cda19941a29093029e44bca418d41297a522c9f28ad2a97b1b3c36585730ade547c15d93e516d5522e2b8820f184e30fc1c284d91b2144be59f8c5f15da44bc5c3547f876a35daa3acdc125b151ce1b9836f162951c62f785f70cf62c5448f956aa7cb51fc66642bbb04a0aea675c6470006522a673c33f0d964f924eec2db04e90c8e6748ceb076e339a15dc9dd0ae215d415d93cb05764d1ca5e866d0bde17dc2fc867b064606b4a3883a100da55aaa38d347035a061cade83a0a58f17e413842bb8576608a6aac2470445354e06b93e485770aec62989dd0abe51c2629c66d0cca1b5c32086d493bb0aec4ee8d550cda199462986d30c8e354a6aacd1518a71914320945093bb0aec33685f70cf215c433285af304a1b5c36984d70e1e2774323982d258e355462f94711a0634041d887b710b21c7c2a785130a12314aa38c041084252f4336867b01ae055404582412cba0c8a6aac2bb0cca16bc33686d70da61c3c9638041297a3554210866d0cf615bc2ba8205222a51d40428323064e3524c1c9470a58f19b42d786650dae108415d86d30c8e19ec2b7983f222a0c9c6a4866d0cf60c9c19181c5008252f42b88d071a5e4b1ca398a82b07f19b42d7866505761b4c323867b307e61061bd82ea9a5f61041db8d4f0b1e34bac20cd310b1e3592c1fc1c505ca341ac1ec5f904e960b633685af304a199415d86d32beb191cc114d498ae215cc26183fe989f346c2bc8d3897fb15c42ba93ca93bb6094a5e856f057619b433285af0da61c3c62d946d13ba1b5c26b8647305a57d45e9836f307e2ff4c1e854e97fb15bc62d85f70cf23524b858c4f0a4e117c5fe583fa97a51b426b983f0a9151b62b789dd28d960fe2b7983d90121c749998c22b05b15bc53f5825b05a6092c1dc41b28ed60c62b789e113ba17bc2fb867b06de55ac5e9582d85160cb415d833b306260b4c1bc647000560c6336867b0ade247c4f0895906e60df4914d2290f6d60b615d864729155316ab48366a917477c06c8f7ca68f15c42ba93cb268d35561bd8d5499fb522c67e4d55ad620cec332866d0cf615c42ba82eb05d205446aa8249298a0a6411180e501160c8c274830f305a57c26aac67b0cca0bac6838d5527fe60860c29230acbb60e41935473823a06dc918546d8a26145c4c78c4ea84717dc2224c5398be145c62953d3849a43b421293d2931f15d42b9898e857715bc2b894232f4a508c19d82bb2cba19b4332946d28e61b441a585711656309c9c388571026571c56954738d9a51cc6df546d867a19b433d86730ade15c43328c6518460d2c6df922109da139c91d8daf0b1e457c6a042c785420b1a15dc711284615bc2b897a52cba15bc2b882bb18b651b462f42bba84636fc910965d0ae215bca398c6506762d044f089dd298234ac26b93870d0e21543f094751efa13a461d946708fa5aec28d82bb094d51cea608d2b0af24ef46d254238cda19ec3329831223652b4a1186d5304210941918327306e51ccc1cc1ad03b160de33686650daa10942af9472b06b19b433c867b0ce619940d681a9247152b62b78571010602042eb5423acba60d430587110ade60c4a56965d0696308c30285af0bf21a0cc1b87cd2bd207ac138836b28465d02c1bc5f910aa1edc1b58274b06b1c442b8834b184d60ce19a87a7262552b62b8856f295a60c28ccc34b1845263e4c791989aab0554067866d0cf607640d78d54b06319b433286d30dae1574388582d836648c2963c67b0cda0c8c1ad92c7074153162fc85710aea5312683cd491a0e340c1d88d00acbb27a4b2e8bd913d660ae2f785f70cf655aab2ec66d0cf61994b2e982b305a608436a8323064e1094a3981ad150960be89b87b0a98b53149a3582d8cda1994369582b8e2260a61a58c28acbb609419d965c9a4f349c2bc8d9eaa73342c6428cf1019204e4a9c565d968a0cb4b2e5827801256d2b2ec28b2cb96096a6098238bf209caa61c0ed29856086336856f0ae2199412386d5303f10942eb581d8e22352e1a594669a13) (ReplayFast.packedGroup 6 0x64010822930560e6a114c1ad0356363c1148ca483db158469081db046224f419a87a703d915861248da501aa0846323829a8393369460f8211025e04fc0a181351a16367466c856100a203940e481ab236d08463b98c3f0c8608c40258c85006e1c9438d8dc10efa084400580a2987f307c01f85f70bf20bcc17c82f519b2363c02880e50f4245340db81b3013d190e118856f0ae210146d28cc519b20be43218cc519b2019c03184051b46313c20580d90c8e15746cd8479088e115465280af275a1d0260fc32d05d630fc17c8cd919823484160813b2936012c3b98da5183e33162b78571080a32d43218da2996b1014627840b1a92366a175c67b0cca09bc1759338987f330409d82311a42076c16082110f471df43d18334927b0ae499c8d21058232d23b9c231187e34840ed8cb30ee6342c3be893d042233641978cbd01ca03b46608cf129b21d343bc9312997b0bcc17c82f519b2363c0a381ad02491dce6598d0b0ee630fc69081db26264f7c65ac2bd198206446bb4cb38192321261fcc3f1a9a032c6424c3f865a19ec332826f267235dc64282eb07660e940618d0b1b4a363c652814d0ac606bc8db464384a2190c2eb49e5827203f24efc3b71a9924f611882f9042113760b4914c85770e1c54b42298ae215d414182291a71072601f982082fb05f40e4838503920df48978a0282fb0aec55482bb127624f40e4837d0bf219ec9dc836902fa28b20e4c1c90576137449d893d06d630fa0e4c1c91b16072415d8d970af70de41ce41c9857615c426e8b910ade2e340e485af0af60dac30387b710ae204c4ef828b0c8627945c949df8bf20aec2b784dd171a07242d7857b06d61edc42b92072bd207ac13941c9839215ee15d84dd127624f4a4582bb09ba2d4c1b7839d1ae5072615d84dd0ae22e442b78b8d0af616c45c9870f170e19b40e486650dae135c49d893d0cf219ec339857306d61edc42c871f13be153c65981c521be09bc6978d11082e0ff46a48197031e115491c49df857624ec49e89de99670aec26e8571172215bc5c6857b0b6257d45c9457b857613742b78b8d0c0e1a0c659836b0f6e215c90395e90af607ac65a82bb0ade2e340e4867b0cca51ac9028b02996b0f34a384cb38576137449d893d1b0e30fe1b7948b16a5277e2898517131e2dfa112c5710aea090c11245bbafa624722dcc03f0aea15cc04a80e70065137626e83790b71137626e82bb0b7207241ce8d61065e0dec54a45b993be35cc2dc82bb073916e64ef81c91abe16e415d85bb065e2474a4545bb8cf617e41b38d5f0b7215c433297d305d20bac0be90df0b7516e602880530b71277e4ef837327c92796305863093bf1374474867b09ba17e44ef836706de2aea4efc1c90cf65f4c1b79569157516ee3d085b889bb15c415d8575045216ec1ce8d370ade083c63295cd09b916ee33d92610ae215d415d8229039216ec6988d3707460d6c0d48d35076633fa2ddc2bb0ae233dc10789e52ad116e666b82f91a69137608a820f157512860438089068912566868cff0b1e3452234d1f918390b6e6708dbe83930724a3b841b0391082e30386832aa64a520e4cd2903920b6ca2c41c99a520dac65e8469065a0aec2f7856f0b7227845c681c901f20b74a498b41049e0a7c324870f18b651b4343962d0591072693786cd24de0aec2b785b9171a15c463289df28ce11a4909949d1a520dac1058cbd0c5a308c1a58c5b189e32cc0e48cc50942125499985bb10aa208c95c90e3053e30fa0e4c49b092e1374663931d039206546584cb3989e33046ce8499027a367c98e81c9032a342a627c40f0822367261fcc3f1966533469e849b196930fe69094cd1a7116e6937857104160aeca338c4f1a52349ca49945d2776163c2058cbd0c5a19b433c86cd184e0d2c6928c5f1b3a136461f85b909a20ae40a48344a927053cc0445b98ae20aeca338c4f08d2484c61386cd0b7234944118d2121c64c4a693d49304160aeca338c4f28ba4eec2c7857108d232f42f7824f0c92309c1a58c5f0816012c909949d1a521b34692851b1982349c0c781952a71524e69494718bee065c22254678ae215d4a2b545d997a15c42b9841508be0ff29ddcd9b0af2348a937cd2908d232f42f7864904de036412782bb0cda49bc2b7922102ae52f48eb4d2988d219b43328d2927761b429f2c91d06de51c2692c5791967349424d8cb2a77732f4323983c9b6b3214644849b18dd34a63668157041632f423482bb0cda17bc2b885750ae61924937824f01b20894a7b94f3000600cc39089e719c335042c78dae841711a46df86cd08d2368c15d85710aea36d46708225041634fc0438d293012519a694cce10576082c043834500fa01d42348db51b46361c6be82df2a7933862fc945c841711a46d18db5081a00f465e862d057615c42ba82251a7e012ca62949306d6082c1a2980905720b6c6658d29027a126c60f899b0182022a105c04b081a00f4234832d057615bc2b8812f02a6053c0a48d151996338424d8c23184e2dac9f2820b05f64eec91454938ae20aec2ba822508d234fca6285f91b0e01b4a49814f2a7b332c24d948b2f81531615d857119ed524e2fc806d01160a64c1e54679996126c9f28ad299ef24f44f3820f11d132f667b945905720b7c2348cbd1b46332c6df87110d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x34dc52f852714b930fe25a801907820f7401f8c750cda17bc33c867b0cca34dc66c8c6d035e069c383923d19b605f24eac4b518de006401f8c75079a157c6da93588ac30554a8b430f807e0c3c63a44e580320f34a11430f80320f3402bc5f70ac100fe0318019019203146928c6d196a2ff46468c791a92321c1e0858f007e31c402b8c7301c60c3c1f493bf29110c3e6a48c87096a322a02bc0191a92321c1e084e518de322c25a9525105d00fe0648d25196a32340628c6d17fa31e46a48c870b1e015c02794c3007d015e00c856f0ae2010467089d4807f032469280c518da2ff463c8cb5191a3524643858f009e006433686790bf219ec2b7857118e6015c01f8145187e32041b381150692320c0db830f0996474c1248a7b19c315e463b4c3f819234940628c6d17fa31e465a8c8d1a92321c2c780190ade15c41378c770af230fc0db8a7a987f19b42f785f90cf615bc2b88c8306d204543838c3f15dd015e0648c731a4a03146368bfd18f232d46468d49190e163c02780c1003219b42f785f90cf615bc2b896c904de31dc2bc805713aa34f48a68c8306d2045453d811d0e0e33845c44057819234940628c6d17fa31e463b81db003232d46468c6f01be3524643858f0782015c031803d011a005438b87d90eca53a41f481610a62322a6afc4b1021d35360318061100a16da69bc05f00c634da6a4c4551a8b15c42b9955e9a7b06dc05b4cb5884632d269bcd37021d34ee1e083e49a735a540864d378eb21f541f249dd847a08fc11c89dd1a8934d66e08749304e028a68ec40b232d27762fc8d1d13ba5162690d5450e4932ce6908cb3290d349e2b785711a4d34be23994ac9a53094c8394d2798a6175a00cd83b0031349606680c918f53486026804b1a753446013811d016d342e15c911e99ff094c8824cf78cf219ec0d581a701ed33c60d595f099d7074452e4ce1871a05f266fc4dd03b13376223852f2ddd336e223852f23dd33666438449191513760b384dc8e6f1cdca8a4cd7835a5522663c66d0cca1b5a660c1312f0132f627a84b5269932d62b785710c8a489a659c31128cd329623e84a8990b181c3419224987f0e3c0be4be597ca47ba60fccdf183e12bc2588cda983f36a425a8cdc93bf051c97c4553882e3522010c10f0eba1fd42714019a846008400c8cc10326342c4ef81411b3a154c6d249df803233040c98d0b190a063467894a31b821dac06480210a7e072a3f8c0c92a191346336867900a20154268473981c6043a2dcc1512a2d15860c98444804317dc0108444824f150cadc40218032330401081931a1636943668d63032e0ecc6bb4021824e368400c8cc11b3a15140104127803233040938d9d031a064c6788d0b2d7a3212272c04f0b7107262b885732fb1049e00c8cc10cda19e4210815109e25fb40108019198232140a8842109e212b40c68cf1007e0324a868cd901ca447c91891d30682358c09f94908043064c6854019804203e433d8665308200846b180191a16277c0e48cf101be00846b1813b024e03f43a6877901f20bac69085710aea4f2c9898d38803300846b1813b0ae215d42728019279634e2272c1c919e2037c0108d630276049c07e874d0e6e35346628c84824f072467880211ac6049c09d80f9007219b433c867b0ce615bc2b885750ae619941608d2100820bac10294811e6e44546a680891b4634e464280cb0096528439a8729271a32d46cd948d2471072601080f90cf619940e482ed09ca52c20e4c1c91a16008407c85f905d6061c13a44e5983e072665980211ac604ec01c85710aea0ecc1db8d771a9a09bc9e58d21190a34e416081db0e725f1a093c56f0ae208ac11f823b1b46353432284230bad00866d281271a9a30fc68580cd027232f401080390d96368c11e81c919b232d48cb87f10d9a36742b08d9f0932151c27245619a9a063ca3f41c9987e342c09c8cbd03921d2406e937701fa0ae4a2c8d21058635dc0c78d9f09321582627c23d271930fe65e85f70e5706242224127990a07246e081270e565464652472b824e1cac65e81c9187e342c09c9370987f4b44336866502a6069c8db855f0ac61b42093c72b01b232f40e487490cda19e402f80c9018603f46858ca501b603740a981a7012a33648db80b9024e157c22a84ca8e5732f415c94591a420b0c6bb872b0192307e0c38d0a8e5707246e080a3001230fc15c94591a420b0c6bb92d11b4608e465e80211b3a313c09e872b0932307a65eccbd039237046788c8501be1d2466380fc997b07246e08cf1190a331465e8d4c998f017ca504cc58196528265eccbd1a160ae406b815319e232140e48dc1049e0d14a5080c3194a013c675829a997b33c4642953703910086025802128ce34e261fc6cd1b49279606f89e4983f063c6cf41ed848a457a0e4c75503da0724a334229a792163c00983e883db08a466c8755105e07b46d0493d895a20ba3d3c0c32f19190e1c38aa68453369469c82291a9a08bc0a4804b00721b2c6d18cb50c861c9406080cd018e342c65285630ee706ac0ec4643827a15863668d9c845336941278d39009600e43658cc51b461b341198d9d027a1c94060821083db12b42b88573096212d46ce8bc91b35072618882f329523362010c04b009234e41888cd8803307240f682f305f20bd465e8cd91b1e) (ReplayFast.packedGroup 6 0xa2c31480170082181445a978f06fa1a8c446828f11820dcc9c3884f218e468412b8272916b1a8c8b948a98716570200ec8830516000c020801d04f222a400b80030d0e238c02095a70a265f8c139401d8006238c1c2801c91530de44b148878b5e58f2441c629002e0dcc35188830c0a4e1c42d87bf11520ee41978887111b18a448691731176570449048878c0a21f444395c128762232454c6a306fa5382441c6a3002e000c47188830f76258ca1388a89107000c00b832f003b24dc48688a880371a8c3859080802f22d4441806d123a005c48688eb00f6006c88e86290006246414786a3284e23c41b79641050a242cb068912802f000c48c88b50c0a005c48396a5106a1c74a8288f8802f23d400b80770176000c48c88b5051e01ec14d806d123a007403e88d71cca4a2c7f6844907fa3f7a46bc06d069623e2001c06d0006233448e48d387025702001c04319ca01b403c807700f601f434388cd02fa239c8eb899b0c0e117c00189790e1e25444e7884f2c52431c4e094df0862259c31d90fa919b1c24001428584b20a123f7c7ef03952326150934280db01b431688d700da24cc30688cd06d65d0442b88130c0a5a9446448cd8c0a010402182792c620a2c2228513228a5cf2464c8c9119a485445a48cd918201b4aa7884f218e0a841b8862d00ee010403d9233069e095c46648c9927e24cc02189311192230445d82a30d360e34ba395dd11a524c649f806d0c0a24c44628920926324c4036493f80da18b446b4931851e24c2499c6810d0a1a0cb65898c926301b4302860d22e2585443248d780ee010403d8261119b0a6c13948c586de0bbe1c788cc80db01b446b88c505de0e2446442ef80860bbc3038ce513190bbe47c80410d0e24c417788610e3a1b94373851306d658c4b6a493188be1a5c001870f119225b44c389932b8236c42b8861f128a576c4c148df8c3e5fca46bc8c506f660dcb1748cd84b25f6a462c06d132d17a634285352f250bbeb7b86f30c32117c462406d85de01b434285e911760e2430d807b003644740218ce5014224c449986070d2e3214bd98373201224822f4d20f242a254442790c720ee1a149199167127e230445a88df06de46a415085e9119a000c8d7870f118a14bc46b493fa0ee48cc8b3861b2e0a1bdc34c893f04b20dbc8d5493f92ba252c8d7893f0a5e000c387895492a3010c67280030e1e25441b987b7266627124a8c90b2f3e241a481c6972e090bbe03688e3126e0bbc42790c7242a246446d8963301e22a246dc38f25d50bbe4ed97b7120626ea036c06d0d0a01dc03d829b1936329c4b1406d85de1a1403d801b05e6447405088df0086339446d8607070e326c91288c106d6098403642ef85de45c4430871d08625b5400185130c8e4b8c1b5962e9207010caee48a1841e5fba177c2ef19420e1c450895111a6240c30d837320f20a2c653c3792c5d25461c3869b0d0a5d1c14e829f27ea220a450c69b0d0a23c44a8829f2e8d0bbe34d86850d2232841c388a112a25d1c14e837b05dd32863428c9a991b0a7c6464c9fa32a44ecb9e4c6d88924d3a4edcc6d13b53276196922899371a6c1b796fa8c6318343184c998092330264bc6a50b861b4264ac60d0c0a50ba649c049249d320e6418444991b159c8f34c898c0a1baa63dc60518f5320e21684788b77247415285ba99031ab49964c7b8a565a3a638c08f01864e62636c68f2d9530fe35a8691054a596261bc60522d52ff61c1851906de1bcc89d92e293ab226429b8892938f0f0403587d926da0f924d9c5792a825aba4d2c0bb005600a404b809922065a4c1fe477b81a6105422a94cf07f91cae9ef85a5a6aa536224ac6af21010c3e8cd913b2f3d089634f85a480af00fc2fc805701960894680938f09c908961878225018232d49108211849e0842187ccb5198e089618780570196030c2108495044a327c6a481550ef5089602b80c301820c3c24a89a51a9232d4655842100aa07242b8857307fa32a464a89b3268e32841128c9d05f21cac256815500be19b433c867b0ce6199466f8c97247202449a6819309ea329a395c0190ade01043958930936712b40aa805f018200642f7856f049e473c88281d90082324cb928c9b261215e415c89c713660d14294906d02f926960aa84210ef719b433c84d509e11cae2bc8c9a892b015c06580c3007e32646808d49007e32d45fe84951a2a34340278cd10842030400c83cd0cda19e42b785711a26135425a8c37134a33f48e7824905d605448e9430f807e00641e685f7088a15642ab8d1680af00fc63a89d5190e015c2af94830391015e02b89d5190e0154638803f18ea006433686790ae215d42b981c9095a133c187841718de0ff4417875b0ef630fc63680c718f632d4646872b306a4f2c0208c792b1631da395c019079a17dc39581c2987f015401f8c750cda17bc2fc867b0aea15cc0d781a719ee02d464183690e0e00cc919817c80af00fc63a8019079a015c64589d5190e31c401f8c7500c603043368679187e5b442674c3f98de037400c83cd0cda19ec33985710cca48ec20b8db5191212c4a9149d598e20064336867907ba0f041878c6f01ba322c25a84d513aa30fc6408cd918da112469b4cd9896a00641e080c1249a111c69b4c81987e12d400c83c10cda19e433d8665247a)) (q (ReplayFast.packedGroup 6 0x21543f0967508f6143c43a899f12021a9c1bb90e48a1f5a0c28788fe90df1a141b9862b007600e44db486b929e570c4a4462b90aa4b8a0fdc86f0a2600f400c803703f6260443a920310d626c44a786e1114e1bbc1bc826108ba226c13b870f03f2475c3158600914f00dc1a5889b86f23872435c68510ea480c4d881051202229c1c189bf069625b444d41fb841621ac0fd88ee914f2374a4788dd05421e5c1a788550bbe4fda0fdc1fb0706459c43090990e3a42440ac95a283f759140fd88ad2886274c0ac88a710f6598c8d2974083f7570c01d86830d0a1a1c43888f712fa26644c591f90e16006c0fd896b12a20f8c7c748efac8a222a435d21522a221aa437c36b06de0dcc436c86d10ea240491a894e90db21bc43691ef11dd21beb46886f1475274e351870c93930e1c8b3499181d25822488c51910ed237601d803906e25caa43bc47f2ce9082e43b803b007a00e446e89c913221a1428d820b13a604144888373266621544dbc7e10f2e59d432e82ca91bb21dc46e8115136e0dac1b99235122126de46e811510ee00dc90a83790a4626dc94d8e1a91bb0dbc46e920313a64a7c488887702094a7e1b7803b00721a1ca6f82a12e51480e30387b72406160601d803d0d06160294dc51913214a3e071815ea5070be4b3d44dda94e0b0c3bc874d1335000e00184dca3a7000c8e9526f800660d2936c0032915263e001898ea4a7000cbfa524f80064a0a926c0032ba948fe00195a48e43000c39050b5800642d221ec003087948ee00195e2a473000c94f435f80060d7a5ebc00317ad2eae0018baa9477000c51d523780065a1291ac00325ad48ce00192caa463000cb2950c980064322914c0032bc148860019722a42b000cb45434d80060d32907c0032da5428e00190a2a40b000ca20520180065792155c003055547e600195e6a3df000cae251e78006511223ac00308e9476e00191daa3af000cad44105800604128e7c0032add472e00191ce82e3000c0b851bd8006512a8c3c003287d435600190d4a2e7000ca5b417b800605ea8b6c00328c545560019154a183000c860516b80064c628afc0032469454e00192369093000c424514d800648e28a4c00324613df60018f7ca12b000c84a49b5800626d23bac0030ee944ce00191bc909b000c426512f800645b288ec00322a54466001914c9087000c42150f3800643ca019c0030065022e001808aa20b000c9fe51038c36367a873c407138d0e8e31083a2a1cb000ca458ce0a1b71a0c87250a58dba5c3a372c5df0bca5e9c3725073891a121c2015051af4e5d02804c6250445352e0018d4a9f7704d40864db58c3e5f326d8c6a72f11248611a89209a6b032469a49b3847226ca00ec2a10039049e06481269b4b0dc4b5f4bf38a7e2fca6d1c6892f85368637797ba9b3f1a648994d9d8d0a5aa26cdc6852f25365e34296289b1f1a0c95848f1a77a23c2693c4231a4d361e30393409aef1a1c1634cdd8dde33721c5c0cf22910bfe1c582fe9ae71a148e54d638d22439a4cdc1311335358606f94aa91eb034c47a4d3b880e34ea036c41700d934f60688d3c9a4b0314a6343f38c3e0fca690c4892e690ac6158965686731a4419c4cfd8d224a92670c6912535337e34894d499b71a449ff4cd98d22503a174c69105d11d3e348874e8cc7198c33286670cc20b8a660c6852e8d32ae2f9973a99531a1cad34ca786f65892650c37b2c6532761c395ec93d317dcad749db89de4f8a4e7c03d24d927161e1937c938308cc9e249bb8006109412889b49337037407e4997878a547a4c9c59f2475160e3488582931b0c4493249878262037425a89192929260e7af83ad1fe925e638e9099054242949fb496d80061a8c86c96dd09de436c2e8921a92cf1a64ba649638a2e146c4c2495d93a2146c4ce4955871222024a8d23f129710548e44317862e19fa395c1db0e550bb634882ec928b024c06287470e921cf43af876b2646058429381ca927f1b0435c93d89277033c8704937800644648c34933881a125cabe4931888e3374b77852714e1134e00184d2924356dc00581ee923b00dc69049198e861f54056800d07c9244e11a827d2a7d242e1e0840707a5241e12582df286a4f0247cc03701861c6a47ac455017123c60a8841d09e21b1c35e86cf2a6a0b8c9e084892b2123ae35486d691cf000c33786d12ac6094c94748e386424b8419248d78a6e2972249c4931eca0eac7aa4493876e124a466c26304e523060d99622917700ec98144ab826e043a252c4ab0c9e129227fc7b523621ff442d84ff111b177437541df84f209d40ef82048b77000c86d407d800601f2219c00301b201f686a91cf0da501ee2e6936e80f30a0c9f0800b016101de0018051240101b6261805b005e0ffa021c6850a32494cafe4041805610cca348444802f17d413b4003802e233403b807b05360104001401780da000c03c8077008601ec03e927b23ae005c145804186f658ba00bc06d11ce483c4b3838106de000c15c8017193a16ea00bd20f00da259c47395cd1275000e03b807b00060a6c00b804100fa09ccbf1852308f121f6742905105063eea00ec68706e25d2a00bc01d00da000c4f4801700ee01ec14d887c9107063c7f4487d80da239c9c3884f218e537c6538966803b223443e8883051e0072446c01d1106) (q (ReplayFast.packedGroup 6 0x8c41609832a3ab2d648ea832f163547be14082fb001547565fa8b9b15860bfc5ac51d3850631c23fdc4850ff65e125d5c68f1755249e49386f297af1c245eb51ad8aca45460a980d709a544be2b7860085ab1a4416a511d8bfe17d4bbd510586e64cca87cc04f23a50f9e1e087c10f8e4e541f350e5847e00e409d938c84531df43e78228a1bf1614a7889970cfd1cee3ec873aa17307742cd8053223a5d4a855c0ed2be5421606e9488a05712cc06e9522a02f0554278496785420db434389669ae700a46b94b0385420a8c5814fa995ae14cc56f4f89977614945e24be581a2022a53aca7517ca29e270dc05100a60c826b9c027056d357e0298247011534e6260832697e72fcc8d649b78a7e26da652c6110c1e182c5624c6988ce118c0454c01980214a42968b2c98032ccc2998b2e97ff2cfc59c852516611a26344868d16812fce35384cd13b21b441fc926297cb5c745344b53a02e3ad424d902494eb29d4538852514cd29d6296852914b9276635389d8947706c40cc49d9add61b424e9d4b9297d05fe0bf852f0a5a290a4d8cbe7136126fe2f5834e936f33742948a4493632f945f98c4893532d4c14f8b14933f177432786e309f12666433871f2815265634383712b41262e7c48ff105823aca4c0c1ef26aa4dda4bec487214925e6348833b0da525de1ca88b086a709641c7835292db0a841b6834e92d710ec92648518a9a2144375496180fe0d124a8c2a506760bb20bcc2b502f20d8a4a7c3870d360dbc1518949993a567c427980a928706fc0e181cd025124ae309850e924f184c3069084922f097caaa4911878a0f6a480c24f11ff092c13c48f7806e032c8cb4021826e0082477c37112f1132e243909f09964ca246ec05303ba4802469c56f0d1e19fa438c8710a5249fa463d80f2b7a1a5c469817714da231c34b8a5702b2192c6b9851910c21ba437a884f14ea460441d845d1495231e34b88a514ae05dc53688d30d360dac4ff861b06e64e94463923514e9234ec078697071227fa463caff301e285237ac52910e21bd437b87fd215522b615282e8914f00e409c80cd0e35002e11793ad0e8202ac004800b1a71226e0a89512912b038c6af4879818647943d3487784920ba243ac6a50b7e1a3c369487190ce2164294851725e121be34886d290db19741a84799acb658d210ec86d20da1884b6e890d043a1e6443785310e162fd2437c3990e1630c45748c5d301e048c30293f9022a234c59d486d843a1e643578a7513fe1c3454086050e16006c9618a4b06fa0e54298811514c6570427392df14291c8e1c0872290d71944ba04799a5161894836943b0e121c2c53b8a3713f6294c1b785190f311c8e1b78722843b149c10e886d0c4a4a2c836943b10de27cc517886b0e122932437c5250c4a41b441689f7287628cc945886b0e122992436c21d0d5e149c43690810e1218a4a1d8115121a27fc4358a8090db2b14525906d301e188408a8bff10d7145c40bc36f0f31087610e85291506149c60088170a2e603c08a836f0f32117c63443f384825a1a10ec8170a4e14a429f821d17ce0fcc52745a7891244121f9d80f17420e04091897b0d66145c1b78ca90f322c7c60183f30b8e0a1c0ac923f0376034c045837b06710a1e1b79663236213fc42d864f0dd1087640b853f0a5205f4416852508be3104533828707ee0fc435986270b5a0bcc87f8461051e0874045829b025e045c87d8bbb0e22299c31385ad1ab63bcc87c811304be098c3aa80331b82059c78f815d014a382a10ec6b3043a172c2d345c7843a171c904478984c605a48c44287ad8a170cb6286272b3a081c2d7882d188210b422c80a9050e1e2412c86e117751e262d7886b04ae0a1e1478611050e1e2431a486b82fa1802416c6b30c4e16b4c0c83f925da087c12384cb22be10e422c842301a6475404544cba5da6064123821f07f21acc31385ad09965d5c090814b225e474c22c48178a52149457b86b30fca189c2d68add140660641fc8123043e20b48af84d48fcb149c2948ac88fc70dd4130820304ed16762ce90de8f331814b5386ea8b0310bc1e544a58d6e2642166cfa92055082e34388dc83f707ec10582cd08de276430386830b02205c3f1891113290b36166837308de21e40828916859b148c16684a508de00dc4ca86850a3221dc3f281050f32245c70d88dd06f22582252c07300e221e438785cd241a1b6435488fb06890b3626b84e708de00f401c89951352146425287df08ba4604ae489768417082c43686050c1600ec01c886b0d0e0dcc9c3920310ae2154427898b10261e5c83b868f059a4cdc196892710de16bcb0788c690df1aa447586d309ce1c2c4be922d133121ae43688f706f623dc438886b06de0414901898a90db1a1428c887725025cf2435c87111ee48d44a1462b84960d12287c36f070642e437941fb841607ec287898110e2147c31589990d2e184c435870f132a1814436868711ee48dc4a1980b07064d12436c6050c261a5c4388c372f660df44a19205112921ae28f80371c4d18ae105870b00365c544b595df12fa100cc03450f83f621bc287836b06de21b2287c685007a00e428792e310aa213c3f090c7094a59d465284d708f621ac32a834b286e240496f892b0f5a2342287c685007a00e42878ca50fc218aa287c68525c6) (ReplayFast.packedGroup 6 0x389a728c07d00e60a6a723d22f2651390634882dd0da538ee7f48ea9093a3f6271cc6a32ef138debdf8fee9c6b3df491886d31abe0c9a2e5c5cb01153856290895e9c27167c1934e118cfa0c9a707c5210921383616b867e9c0306cca724dfd817606ea69acd352a6537be12f884293670394ba7484986de2c1a2dcc70b0b724ebc865862d05361084278814b025e432c31685c5085a111c80b8849275e26ccbc786bf0d6e1b3436486dd307a09e413a90fb04c6097c0cc81a301ea539c221852103065474a6e82b91f2638d46f78dfd076a0a3c1db8e0c9bfb17142238dfd269e4d5472d4def9bde4d3c70892d11c8937be6f78deb076237b26fcc2f9001526ce14d971e90931c2c9d790cb136618b41bd829b109137de0248e3a93671c2c4d94dd7883a0f14ac849b38dba26cc86586b70d9218b46eb862929c210b4a7393992ffa4dbc657818f26e13786aef937c9bbb052c9584dd78c5a373686585c49b8b077480449b3936618b486586290b892bbe1d783b71c1d26ce9d786bf0d6e1b3436490cb06d61b74316928118021c1c74784210b8a405c27893bb22c610b409781510a260a6c9cc8601119a097c1bd82391b9a26cc06680c91d463744a6e884a9367432c9d7862d0b8a108480b84f1025e054414d8dcd00e2210c36e860104ae0df4577884b0736116417984471366535c01980db1bae371414789ed13e218146d24dc59b8a378c85d8ddc9baf4d3c05387350eae043471b83b71c7126ce6e9963d1c6a375c6e889b3268e0edc70a4dd7a69e029c4298735268e1d2c7288dd71c8253647354aef884213c40a88dd30c5a4ebc865829b025e405c2e2837d073206eca6e84552c7a3b4c5778dd113660edc709840b1c2926ce39290e30f8a0edc4d94dd19bfa37446fb82c11c012bbe05388530e6a37047e987570ed6072c1db828f1bc22bbc8028eaf1df214948424aef8b6a16cc5774de1953e2b545588f9f1595373636e8de11b9a537442592d11d45373679a80cb1b99378622386dd1bf2212c1cd8e3305e638446e18de12176376a708d34f1c8e214a6fcc1bb29ba11547698dcd1ece214a4d9ce111bf226cc70a42399f023e1c7bf82391f814efe16a8e94a5034a0444d844303354d1e2d985b514f5391e725840f1c8d20462fa85ef05aa09ca1aec35d0cf617bc91e835b2f1d0d7636e867f268e0d74b03978e8aff16c4408857e97cb09245f253bb885a111299ad2f726ea44541934e8b84924dd488a93349c9f3a2c7274df39be631c472553ad882e10029ccc26d0c013a3e0a58e8ea71f4e3c1d583b71ec54e3e7e683ad1e913fc6a7b94f303053ce687592a09deb3bd47f882fb1f393cd678d8e931e7e3cd43958f38a6cf1cd4a8a4ff98d0e5d0272bc04d0096011c72b4eeb80523baa6e9c039007a00dc6e94e95aa3a4dd49b34e8782ce07e40194e3b809a38ea727ce4f1d0e04d474a4fcf9f9e0ebc1db8ff8a6ff08ac1138f929f033e1c7c04dcf807200ec01b8dcea6fb00acb1550ebac7a43ac15bc1e5062a0ada9b8c42119053f5e7eb8f3e9dd700b40c14ee79dc60ff2471c6af11c53b8e2b9966a9dc30e640e04e35809238d2769c0491dcd3a267698eeb1d123b843958ee29d1704e474553478dba1bec1ab867e9f0f08f411a823b02023e1a7eec28f18e13f5e6f58f411db23d2c7198e45006e04d420793469fa73f4c7eb84071fb93f4e207840b1fa53e060808f80a6cf15d433f410182023e4a7c0c237047e3e029aac3ad07663f14a738e5ca6a3102c94f53478e52023c9b34aff8b1e2bfa773c04d00963b9a71ac04b008e38d29a2d0e303e138ce0248e32a3eb014c121808a9db7011c8fa4773819e051c3b94e3fa942028c0478e3e9c67011c7194e63a6fe349272fc3f72b61393e09d813902623b6a194ce371cc6396c7278e5f081e0ca25f2c04f17c94d06029808aa65b385468e8e12a6533d347e483b31f854c7638892838d4653826fecdd11c1637746fe86cd2506380298cce65269e382a173c249049e0b9a984c69106821b5a981ce45269e37aa751cea31c8a030c6f54229881608a297cc0c52a1925e6354897890f3150c43c52f18e4260027e7cfc1075a3f3a776ceeb075a3bb2745c13f02663a2a970c1cb1d4703240628dc49c5b3a9c6e88e2d18da3a8a750ce9f2bf63a8231bc2f72cf518d631b85d90c69026e3558625013600ca96bcfc31e9a0eb47e848518a2e214204dc09b033548be145922f076a0ec47aa441380aa104c0454e8f8dba4f9c37d93d89c5f052418881289baf3a3c6eb8e2f29464d449914e3b808e38ea968c0c70196370a088c0dd02214b2e1408c70a22304e488881029ccf103c94f4c9988223262706ce0d18e2399a68ec04d1a394ac6076812898031a3c85e4bff98022ffa952c4c3029613c294fc04900721c6c49ec753127a13c294dc62d0e214a060aa9512a4ff0afcbb55237812605823f2c7e515c9485690a8b4907222ac290ac38d071e2a7a906cbc506fe2dfa18ec31d2b293e8e88f8691062d3e6634882d90cfd3e4e7cc8f93047a08bc7d14f939f323e4c1198fc09f3308c411f823b1f313e967d2822f1f8548260ee91129f0b0c34b9742c3857e0b0c7c2490ba742242a901c3c11a6d379e23f8870801709fc005431789820c5a4c3c449130d37366f48dcd1bb637b46f3813105f2)))) (q (q (ReplayFast.packedGroup 6 0x6cc1fac49325ad0ca688a827284ab124c1f08f7f1fa108e606985c482d305a404a81b525361ab4a70957082d3061c0c5816d02d10406080823883cb1b8496641699b8606cc1ad83290c5a1afc36486b71b9a261c1fa84bf0e221b74039816702d2000c019867f03ca078412a4987affa261a6e6c3291b8606cc1ad862d0d6e13ac210846125e21c8404584d500a638441ce4dc38652544494d49878842020426a867d073a0c9c1208dd719051bfe7278f531e963b6474993511e850ca625683290dfe06cc4c38e971be239246e28edc930f12b43168329272e1714060806f00061bfc0d987e50d6e1b2435f929b0dba10bc4c384bf195e4efc577d6970889261e1db89868fcb38247778e611b8a3a9237fd1ff0fca1bfc6e647e595de37e21b3c7e50a5e14a456043298c5a1714037800302d205ac0b386b70d9203049cb83291ea60d9c0d98e4f1c6637546fe84d509124a6c77096cd085e089c60896111b8637cc2d988529b8b37144174dd58d923d4c35f85c5018201bc7eb83e1222e32bc25f871121463ce21b3c16b02ce1adc35f836687c339147a48f4308924c0a194c62d0b8a01bc001816b02ce1adc35f832906cf070409184c125361b74383881121490ca60b5862d0d6e1b242e280c100de4e5c256836b0366393c1948dfd1bee1354244929b1dc25b34217822718224dfc1bd96111ba60d9c2a181cb23aa54a43b485b307c21d4c786882f1d8d0d9e7208e0f1baa3b341b388529c1f383c4174e419e163c542c78ee89c1f00e43aa87591b820a441db92d9265937f631685c500de05ac0b386c90d7e12fc388842f06f632bc22290eb089d0ca60d98e4f0b8a01bc00186b70d921afc060807f08424e5c38886dd1dc210bc1948df709aa38b4b66848900724dfcb088fd31bfa150ca944329897e32bc33f93bf1bfa150c970876b0ede3704194951524e637426fecfbf1de23fac7538fd5047e399a6e2d5770ea92bbe6e28aee9bf338247f38e6118da3f6a4c3cef71cd23ab48008ffd130e3ffa6f6c51b0a322b7a4c3c40b130d37a6a3083b7269e385a6edce4d269e37d26e6ce49269e37c26e2c28f076e31c47344d7385823e4266fce83269e38a2437d38f1f7e3fdc1d78f508b7345048a18630887310e4aa64367881e102c76141ff83fe4dba005c5b92162002a16bc0d324cd0946af896dd1365002e2dc825105ae002caf8862d10de492c2f786dd032e17d413b83672a6a4f021b3d24b049237149c485ef0d461b740cb818d0bea4a2c1b389912fd21b4a437c62d0b72002c16b924b0d4605449c484f12eba11c414d8e510d1e337a16bc5b9249617d400582d7032e09d216bc00b05ae16e46b9924a85af21bc00582512be216e492585ef0be61a8c0a886dd0c5a14340cf975d1b9a10842388fc117ca1b0c6af899105ae0ddc193977897cb39047c39609005e0f6a437c62d1bd109462dc924b0bea002c0a8862d2dba26cc6ed938904a206340cb819304ee2f940dd425190de0944652c0d9053521be92585f50d46054465280e70316042413b93c110dd329692585f51bda5b744d98ca49bdb064406a93929bb7002c6ed85b92496065cb8f4ddb8b72492c00596dd136617cc0a8862d104a376c3678ded0316391a6f6c1bb21f2034c9cb85d11bfa00acaec4ddb8b72492c005862d2dba26cc4128ca51ae7062cb8f4ca5a49617bc2f986a302a21b740dd90f901a64e5c6fe802b1f0e5762412c62d0e0b035c2af85c48dff376c7ba43678cd20c9c1b397788b1707e42c5451d8192028a217c41d085e44c220ec16702d23a1c1abce8f00650ace0c78e4683f70de413985f50dfe1c14357839a801716e4925800b216218b46f480bd03f5002e1bd800b0b7218b4858924b03f610746f492ff09e2587c31685b92162492c0fd841d00164bfc278828b25161a8c1b580d91ca21a0465280bf8c0a5a7a05ec4430345002e2dc924b0bea09d431685b92162492c0fd8de92586002c05e9247036a066a05ec0bd0a46432a05ed2c3216202fc35186dd017a02ecb6e802b004e35ccb088e0f11a502fe35186dd06ae0e5c05e80bf219600ac013851d1e6a58420fdd75d0aa23732005c5b9249617d422192c3216217cc3168de903360d6c13981eb1b9a13bc1be86a300163784aec93650d1e07fc36985bb065a507c44082b31109002e2dc924b0bea4b0c94590b10c5a37a46f682731b9a11c40fd84ef0a7e107474693ad0d465b74412912b1bf2393cb088f370062022cac0822b0016072c3b5876f1b82029c99683b71c153a367698ea28017393c0054df98b0a486a6f6c6a30dba052c9f3802f01e203bc8a64de98abe37326edcf6d089239226e1cded1b86376c6fc8de89c9704e40998e8c9be73e4c6f98f3b1fae09fc725522f881e102c8294eb1827204fc7584825a49617d4b6e882504e5394627784ed1ca10b6616c824d26e943a68e790e8a29b234cb0850bb82ae13c284ac0c50192372a79ed611277520462fa8273102253d2005cf4d1c9a425476f800b1e7942567aa8edf05f23cf2802c3c509213f06363953505c626442488341004a42527c3c68f26de03a49e086d29f030cbc3a589e49d5f3abc7f74f7f875a3f0a79ac49111a53be6332867b0cf24532769c0cd25a13abe7cd858f1fbd3a3e12f82729cd7031c00547bb865e1eea72dce81269e) (q (ReplayFast.packedGroup 6 0x63c35f86a709d24a6c36e81e70c52538422086010be2025c02781b708aa37ca0f3c6dd0c5a11e411c8441088601bc0dd81bf023e130426186fd0796429430081e72b6600ca142c28f05092f967c882c11d9d0c5e35686dd02964f6418b8124960724c4b7789b7149d2bbe306905093d306bc93743c782720f1a4d4c37b2469264606580a692bf14546f34937960626a244ac14111292476302964e91f3011c47c48d78a6a235a43ec22d26a520463568da08fcb0dbcaf54111826204422fdc22d2b1116cebff924e83ff17440ff4435886a3482284ce1b126d129630892b488671084219449381922472217c68730190f1e064953a840b17fc8eb41fb830629a428c8a528137566c04d40eba3a63f42059ce851c5621f4638409b9bf202cc275940301361b1c36686a70c5a03ac36e924504724e5c102809b0d9a1f94059809b0d9a491436784e903360de4775937d231e4a2c8048ded07fa30441478eae81d7026c36386a709d207ec1e382dd2e7203ac4c843c783f6026c36684e9078e36ec70780eb88c203aa1e3c1fb016613aca01809b0d9e1b34274842f078e389c7bb8ecb1fd241ac0648139047a3c4c3f2929f08aa102c82e442f8d8e13ac6d883092f150f1e05984eb2806066c27481fb08c2026c7078f7d29a217ec04541fb8c5a08e40fd420585ba26420fdc09b0d9a02cc3f2836b03065bbc5238a6914a618146cd41838a36145c528409b8136062c0b286a7030618b40fd8665277a1b4ca56937083f71a9c04d8183016613a41e382050dba463cbae8be51c2216140fd43c79ca2026a102c09b03060644b7280b3013606440c18e51040a118427584e91c89081631682390fca42a4b7789310a3629020f2cdd52631060e04d862d0d7e37e438886dd0949027624386a72bbe55cc284924d210e02742fb86df09d21b2435f871101ea079485a8f39078e441a04dc0b309d6500c0cd809b0306428423082050d1e10bc0b9835b016e124a217d37d1e79081604d818308c242842238df9016613aca01819b0d4e13a4256820502e6079426080b71bd108162308ff126fa204479e4183ab3618b49cb80b309d6500c0cd81830d221a3c1bc8eeb26fa0814b088aee830702cc275940303361a9c1bc89e9016613aca01819b013637e4222937d0d4e1b4c9b288cd04e6060c2fe80f487c313ac217422384320c9a04dcdf906f202cc2759403033618b435f86a70e221b7404d90a10c52257a04dc62d0e2202cc27594030d7e1b2435384e904724e5cacd819b1dd6378474686dd01ea257c04d82230dfa0ff47c98e5710de15fc7de83e11c5a30442a18fcf007204e42d995288aff0a3c4fd89f313ea27e43028d96885f0144bc584c12169070636e84eb2f16130466c41698bee17bc2bf8ef881d717f48b640b382d202cc16e960901d6447c35e862d038208e422a84d4838305a405982dd223e06440c581ba82d307040598169019e013c0ab862d09d21af436786c70116092c0d5823908aa13546eb93ba838302cc35e81690c5a08e4027819b036210bc70893ba82d3070405986c70d9e1af436684e902ae18b470480d71bf25b842238e5b1c1e022c7be824b06f24eec2fd8dd70986047c0b445fb8d9e1af49dd81ff1c21070605981570d8e1b3c35e86cd033605ac0b385fb038247fc09184c122e618b470681698682092c9cb8e8f02d2487a706c37b1f5d17ee05986cd0bf61f967138fe91fba3a022fdc19b036602cc0b686cd095a17ec3f24ded9bda38322fdc5fb051e38365668517159517ee1478dec8be318a40dd857f898611620b4c5f10bf61162059c57f02d210840a886a71bf20644706862d1ca2392402782390166114422a90f9248a02d443c84d5037a348433386751c6a26441bb839c9ca30dec88f4e4982d215fc0c881ba9c1b15fc31681690d4e1afc0c88e0d04721154388931d0dba06dc26a8679094b0dec2524e418dd61a14b904e0d8e221b740dd805101ca447c26091491c1937e69de942290231a3c2e886d28aff37e40b4862d08423924a23819b02aa035c045857f035621e49b8457f82d237e47208e49085a1a9c22381650386048c26084c3023e55e422c86272eba0f3430485f11cb64c646088379102209cc46981eb0afe0a3c6f68ace8aff180c2bf4e4982d239240d7819a9c9337e40b48e41088e10840b2819b02aa035c0d68e5b1c8b383c0458df1a77621e635388790da617444cb8df09c8318b4704819a9bf339046fc862d1c8a06bc98e4e459bf2055421080d70c5a3904364929b25e25ff49dd81ff195d39066fc862d1c1138ce098929e9c235844657848909a9383e4b189890a3226ba704c4211bfb035c23c4df982d2066a6fbc04f08aa538c6f9c4d5083b097c8af42558cc25ba20b4c16904aa06c46f9804f08aa1a9c26a866709121b4c20e8997277537ce316823904a935ce7678d73200d37c665784d484ab061c0b482550316111c2568de90366124e2238493263137a63f28dd59bd2376a43cc6a70cce41ec26a425582d218b42e280d710f206cc26182549b873fb49da93189b7311247ef487982d218b42e280d7031612b43f2828f10f11f963f28fed1de6382c7548f4d210a36e409348799c9e21e46e18dcda8c20edc6388e1690f31f947f68e651c1621e47a64dc39c9a31c46fa49879fa23bcc17b8fc28d6f) (ReplayFast.packedGroup 6 0x1084656844704d606bc0ca8e5b17aa0364114426b8c5a001c2108cad17aa111c06c8421016606ec0c78e5b0453383c8e58df11a9502ce35380d90842013c114407d816650143168007084232b421682912a221c440a58051098a036416a807d0d020a2c1b5878f0c1202fa059c62d000e1084656842d052254440a58051098a130c06c836b016606ac22c86090c5a1c44145807d0d0202fa059c0070c5a108465684c306f209ac09182912a221c440a580511a96092411580d923ea43548e5844705aa538c0df8e570166376c66f818f03160a3472d8dcf1d62102c2a1952913a6032471142d5a39634646cc8d6e852318b40038421195a10b414882b18dba491437e878e85230de41d081230af508a622a825500f9026e306860b1505001e04d818f0136001c336867904525fb41ab422981360b543168007032e065427484eb0d9a4ef43648019007a12b42a982b1047243e4223822b0522340463a8d1519623d9c6868d03019604ec114429180320b3c20783230dfe0edc65c8d65052231f237fc03f0f8e1bfc6a742cf807e006401e8ccb1b5a04e416742b1800e18b404d82d50bde1c4433687070ba201440cb914905620de41cd45d180a2047c0db91488aff006420780a30e6a1d2c1f38d6519e6348ca6c8cc288af19b433281ed0da50b5604d8007032a0b540c784ad19f2323c68b85f119c50b5600382d50136065400c803d277a12b42a981971ab236fc68b8ccd1b5e03344ee922f027208a216ac09b031e0b521abc66d0cf219cc26a81971a923be216ac62d0136001c88d8425295a357c2b785ef27a61b3c0cb8d6d1a8234ac67c872b1999001e04d8195000d07961b38ac2813f047c09182d4800f079426180070d92027c1ab8f791ee237d46368e4c86af027c0f284c3000e1b3c364835687c30f0420383e886af0f846e1409f800e027c0f2811f0986026c260805109d618b42208443047243e41e580b5049a0d5a16ac2d529e9079604d818f03c90f861478dcc83cb001c04f809b032e1b3c36484eb0d4e109431681bb0472034c87c80b51abe09342e88df682031f3c1f4409f813e0404003809b0a4213ac87c86c90d9e18b421285d703ca4a2c49890a8813f026c221862d000e065c0c784410d861b3c364824d048e4e5c22b85d109860f842bf9579013d17466a18cfb199e35bc3958d2c8aff538c04b83e088af001c364862d272e111c36781e5272e0204353845708aa135433a884a8873149c3fb4101800e174436186cf0d9213ac353809b032e063c29084430e0615fc261810116063de482b905f080e10e22bfc0070ba213ac87c809b032e1b24256857f1d3237d476f8dc51c9915fe00386c90ba213ac367809b031e1c0c29084ad0afe3bcc6088e0a8e0743e422381e488733b3c7f68e2920be3cc4148c04d0521040618b8702800f026c0ca8101013610e426180070886238c7b38df51ef63de47b88f6b1c9a11241f3936691c718b411c84471ece37d47bd8f4d1ee23dac06583e7014f1cd405347c7827204fc74f4229809a1c9403587c50fb208a237fc04d1ba6437439282cf1b82028c70242cf809a439a146ce25269e39f2003c62d09d2026c08081970886374c21c84c309d6001c7548e0b1fbe3f647e98139019201346e1823921f2111c11589c6800f065c22184c309d6001c7158ed120c2416409c804d080e0b3c115828d21f231c474242cf819a214a148c1390522124a003c4431802065c0c7800684530f049ca83e8800f374c261800702723ac47488ccf1bb23b147648db129460f04a7887351d3a1f1cb574007847a130c91780cd09d613a42568007009a4e3438d8735076e0a3c1d78229014e37fc6488e171c4636c416790f2800f48bc7968e2520a6528c24987350096001c00287c71f6a43e4b5782411f1d10e604d818f013604040cb84ad0dfe3b7c31684391bd63c6c749882f0eaa1d646e087d52942030474685c50886111c22a8f411a763d0a21ccf1d1bea032c6fa84391d311bfe080862d013612b437f80c10192033474685c51bbe378c22384550886038c70392031c091bfe04d81970dfd20f63b4876b0ea637049ad810e8dff13ac27484ad107a377c7058de5026618b407194890eb21d0c148828f1bb238ac94f8d250816372c37f8e24907b13ac27484ad107a238c608c5f11e3d238e25685f1026618b4148828f1e663a4494f8c710816390c37f8f2c907b3b5c72594a30e621cf439a80370c5a3c64779823d271a0a3c78787a71c7a1bfe22a82388be304cc07184bf821e54dc3aa43298d4e121c19484d4887310e44174329873241fc41e85b30bfe4584194963c88734774a50435981c6522215bc4bf00aa0e6c0f3c1752441040604d819501361afc0c781e725361b7408086292a22110422184610c0210d442583592af2015425f8439216a0e6a080d29b03ce026c31684e908f24e5c11c84410886030415b837b013614840c7819725421afc85e86dd0d9a4cf4ad983e111c615fc08043e18982130c1e583e082031afc366810109d61a9c274978b1d4217c425f8ee68be3393c37f8fd3253e3bb215bc62d09d2026c0cb8479018201bc290844104724a6c36e81e7031e1bf4300837b06b21b3435f83171c9e1bf436e84ad2b664e6412f839b22be0bcc15890a5056e15fc7448dd10226477471f41e78136))) (q (ReplayFast.packedGroup 6 0xdac14b829906ba1c84a0f8e0f11be4ccc446884f11aa26e483b890289ab46bc08a43e7aae60d721bac1c1013a13ac2748375133a0d721bac4e909d602740e0851b06f60d74a0f88e9123e0e04654435d852e0a6404541c1800e07046148bad06ba5b84609435d86d60b6e28b888c83835b84003836b038231545e193330d0a56844278b7d20ee0f9c1c191670afd0706003851503821bfc2bd41c1800e0b6a04ec2cf2ada02740e082cf056f001c60d82b7188e11fc53b8397301e2bac9508b8518ba0e1434f820f0ad25f74194c37516790276167809d013f1c24a0b409d8382001c60d8bcb059e0dac18b8c47013e027218bc6850a321ba442790c714ee2bac3d694df170a31d459e42b78d4e121cb8986bf06b907061bc81c0845329bc2938a4c83830b3c2758007065202740e08a590c421c24324889705a9027616786a7090e55b411485f3231e5c2435f809d2cb20c5c0c782b709a90706167956d06520b3c003836b18f228f41b59333109e21540038a6f23021f84342851b0d22070435384d708fe31f4b6784a71456293407c82a506762544193882d07e531e6999884f218e28f463c8a0098fb0a8c8c0868508fe5b3c95c8a4d1502491436492ec98f3537c50b4329859e001c194809f18df55b45d68ad10702304c28b8ca906f62ca2194cc6f013f121c16786dd0d4e13a40b682292e225f84b4b86bf0d920ca404f965898df0b3cab6800706d631e4922890d0d924bb41bd8a938d0a4ccc42a884f218e31bc23f8c7d191e2a4c57a8aa705424ae2647d4df0f5a2c0263ecb512d22045263cd56d06d60dec6394c7797862b8c3d68b7c98eb0e643814c73a666213c8c090c718de5b3c5cf8ac729be2c72637cbc3166e537c5714c45a9be46ecb674c1187060e244f84a4788be291a5fac38913e5203e52881fb111a28c2372c613188901f61b5807d0dca203a5f6c71f25e5203e5228a35266646bc1c1884f101e29b2372c61919ba07ec3728a3480fb135c03e4bd58dd6267c37449dd8d0e2c923e3c5170e0d0c8e1c3917122ce2ba2167c37906460b3cb7087c706d627745d3858705de2b324eec36b13ba117c5ea851717b92f562978517174a0e0c8bf886111de0dec59149dd93ba2f54446845f17b9223632a83830a521bd490b886109f21c744464bd588be2e524eec52f0c321c1c5d283830a1e45fc325865725ba21823e3cc1d182a145c1bd8baf06d62cac34386e9109e431ca6f8ad2859f5b8419184eb06d61f1c1678bd508be2fb45cd86850a324b8c1c18c9b109e2d6483b916713ba2fd25eac4eb17a92fbe1db8ffe97ab0dac26b845f00fa2e6434293330706326c4278b5720ee459c5f789dd91be171c239872080fb0dac03e42cf8f8e0c8c16784eb09d20dac5ea89af177a30444ee8c429823181c1778ade97ab0dac541c5190e0d27760ff89dc8dcb1a1499983830dc92776239808a859f1f1c297836b09ae146c16747c786461f1c4ee845f17f127763e3832306d6117c5d09333109e431c1bd8b1f11c7537c56447c786460dac26b87c7179a3124342847f0a324b8c42a87e109460f346728c5b0ace238a3e3c4d708720dac3e39333109e431c1bd965493af0e04bb34931a1b6181cbca885691c7436c303885710975e5457644398a2a10e241dc34101151fde3038d968f8f2f143c7d8132d9d1cae92986488e0f456c374884f230241dc41d470382464fe22bfc82d16850c8e1bc809b000e0dac26b83231852306c03e8c128647001c191836b000e0f9c3818bc318aa311c999894f0706213c2bf8b7c8e070dac00383e705b61bfc22bc4570af6253c9718b85109e15fe41690772ea915ee294857a88af2f2c148857a85b72f6457c838117b20dec16d43e7807e30a460d8be12ec62eb460984290caa145c90b84f8807f00fc191c5190a36311a01fc457007e0c8c1c18bc286470c8c1c1847f17960f9c5cf403f88ae1a142bf8bc3188e2fc401f93330c321b9637290128aff0c8c2bf857b1795115e22b8c548dff0e0c1c48ab88aff11fc19184570af62fdc90b91f08af747342a9c8610de9115e191847f18c2300c1f3d42926650c8e19185290a6a2fda191cc610a4e300a16dcb4519522be201fcc55007e311a148cbcb05222f6216ac47324a50b3e9219332852314a45e141698a5229ba03ec5170a5201f40b488070c9e192c85641698a2e506c03ec5290a2e152201fc52f17e1001e00380d9084201f43168019079a320c003807d04de18b427580d9084219b433c8cad05225fb48e58cb50ae215d4a8893cb2426111c00c8673032a063c0cb835702d2154c69e82cf011a103c16a857f014a00fc39a83e71a190b5663e8c7318de31dc3958c788523001c03e826f25360a42167c2cf1a290a4665a8019079a52f465a856f0ae2199422b82b100aa0a3616d89d68453121cb85409b890e10c4b85407d8c5a001c2108cad17aa01f4114951101b2026c22a829105190ac635384eb08650a4635894530535026e5ea9511085a001c1b582910516026a148c3f90167189c22c407d8c5a001c2108cad04525444388807d05224bfc0594291ae06070a114c62d000e0a4497f8228852318b40038421195a10b41588710845301f4114862d000e1084656924517aa0364bde9165051b0a2c1b5809b83f6026c135c605228a3222114c62d000e) (q (ReplayFast.packedGroup 6 0xdbc1b98a06991f02440498dca991743cc9bd4c7d81ae438263cc5c31aa924ae4958fe6844719bc33e822298e71aa441d4c6f883e357a62cc3210d5250cc6af86690dad23d647a802b2a6130167e38e7104fe3eaa5dac6b90d820524a814b6fa2723f241d48fd096b3191c3884b578dbe10dc6f7916e96870bdc7dd41f583ea07a2593c0c9018a3722155c2ab22012c2606e91f295270a7488049d39cde4d3c70c43558d0e0a841aa498f9d7640d233bd0651e2612cc82e43258cd619dc19249858d8a3e224b9c485085250c2495cfe30a8e3d22481cfe71fc215147a348c98d0e1a14595483b8d225032395c6850d061a1c59346e586e22322158c4e5056117468bb967b261d0b3e37285d085630b3c91c82cf2e7e0ac21abc6852e810ac639583570e220ac452f9027034657c4399cf03096240c2395c3570e2211a6234872a86af0b3c91c83568c7b07e403d43578e6620ec1ab82cf2402097c31e83a1146e29e41c1817f202120ee399835705611fde1a1883a8dcb1fdc372480f88e611b40454357859e48e41ab85d10e66203a451c16d033d203e1ab88a30742203a451c35707423d8445186471e8d228e1d486471f9521be12f8032901f3ddc1d4904a8e675cfc1674357859e0d5c234463d8dbe46421abc4310dbe480412f809c859f0b3c31e87111eee1c44834902d13620ed47f4846127510b3e1ab82cf0c7a1c448c1819f02d629d4abd8f7920ce38a484a81410e664b6231ec2cf0dc2460c13082770346067c0b595f12446081489981f903ba4adc48386a9064d0d5e31e83570e22117c4d886e48c7b18f4234c469101d18f61b987110a36145c1678b23230618f4907480f9ef2151c83347f78a82150c7ac46e59eba151c81244698a82150c7b942cf859e11a42e884690dca0dcc39587110fee2ec45e28b0b0a5a1a64acb8bbf0d06181c96483a9074a0e1c7a7833b16911fde23486e50e561c441b987f717763e2458a84852b2e2f4c341860708be50ac5d047f786e61fdc5849597176a4a5442790770dea0e2455747f786e64234b7c86830fee565c5d447f7adf22c1a395cf7720ca151483446e588d20dbc2e8d0231eb6151481444698a2e146c5d2851b0a2e305428d8517180a0dbc29685d086af409c2a38f5e862f03148f29322859f0c5c5d98bcd177a0b3c34c9291174d0c5e1ab831708d240b438886e5186a31242428c1d0d0a43445c396b106720b52372c94f0e5630ac5bb86992d62143c2e186e48e57253c81690290a662dbc32096b088d311a439583e787ce2eca395c3570e5630ac32a8c0d0d0a43445bb96b125be0ce416a87108e5714646038519070614cc8c688610e3a1edc81887112b2e305a18bc3170e562ecc5e68b0d177a0b3c34c848525191cae1ab872b167e1a1c374884f218e5bfa395c38320522ffc6548fa8862f0d5c18b8573977a14645d34317862e14642b985d10a66301a2e8c3832186425a18bc317166515ce28c8c1c87cf2ef4b7c8ba686af0dbc5d98bcd177a5be41b78ba6862f30ac4b38c48859f1b145e642b186de28da148c6b124e9027e5ac853516ed027631d86008137188c22c407d8032103c2038dac807f00fc33c86a72fda00fc03e84e9062d01f601f809f031e06540cb807d013613a401f80190ae215cc27582910d9a1c24239845f01160ff4115809d2dde322c6648dab19ea35a4689813b009a101c249409d86f2026c01f82910c8e1c24366818f032a01f41ab81230ba2274c684407d89d200fca3b807d0a42508a03ec379013600fc04e82b10e1201f40be42b1859e491404e803f0ade0a4444e8893112e1fdc451409d813655b401f817d09d20ac404e8317a8ee508a04ec6cd007e1a9c33c97ed013619ec2898195013a117c323913d10de14bc29482b79732253c5ab42b18d4e00fc33c97ed0cca0ac401f809b0bde13ac32486cf1aa65142148c09b007e17bc33284eb08e60ac4395409b86f200fc04d852109c9027e290898e813700fc2b78571000e0dac04d8c1b18ba31645e58c470d0a181c18b97b502f9026e1bd809b000e0dac63c8a58813713a401f94770bde19e4353800701365fb4bc79423013b000c2e88356813715c40be871116861a5c3098dbd2ec646cc148403f8136027c01f889f101d00fe15b803f013e0274145836b301e0f9c1bb8903183a161c5928b650d0e0e1c19791d0920700fc04f82b706ee0f9cc07880f13a226bc49785e11211203e27484eb013a0d7415b45e18d360e1c14f8cc0856f027c00382b714ed0ca6bcb91cd0bc6218437b42b7807e027c15b809f000e00fcc078b8518361a14623851908fe318434d83870bc20a7c194457ba362555a22bc21f006500fe04e803f013e55b4407857b235e115c4e8941f1396223634b892a901f13ac2748e0f06b915ee04f803f2ada0dac2bd89d1135e1c1c4b9457b807e027422bc4eb09d20d7201fc007013e306c6238bcb06d6146418b8c61007e0e0c22b43e78c425b620e0d05d27e63ee204fc3790382027c1f3800706d629641bd8c7887cf0704003837b07ce1b2404d857a8dff2eb42bfcad1184257345b4457b86d631bc639890d25da2a4a1f3c36b248a5b74b868c7318dd01f61b5807d101d0dd64eb8a028383070404e84eb09d20dac1f383750af60d74a0f8e0f111a26122bdc4e909d602740e083e706ea) (ReplayFast.packedGroup 6 0x1f406b800302aa1084045939100fa60f2001c057008a035c00c83cd01ee000c6638c530846320a001c17b008a035c10880f7008a31f4001805700fa4b1ca4b81a082f7011433686650da2454436a40f780ae011433686651a35015e022807d0cf603dc02280d700fa17e40a980570842022c3ba824b04e1015e02285590a2601f40e280190bde199463e926d0312064c02b89e91a8a5584bc7817b1a0605f44d88db31b06364c6648cf50692126c06f9523174e26645ca40f783264404a58407d808a00641e685f72439015e33685f70bf215d48c49119218233dc0e44045803200f407b83b503da0a3436482eb00ea0144022805300aa01bc038805719a615bc03e86470aba17144298447138e321a175c0f703da0ed423b867b05d605442b882e90492352a2b8c477076a17e499c82768adf15bc11f82331a6115be6b582311a7d0bae0f683b508ee17e41758276851b07b41da866d0cca32d436941ed876a03dc33686650d9a055c367824f0ce6525c06c81ed08661c8400c83cd0ade15c4a5e828c8ce711dc0d183b50ce60ae407b86cd049e036421080770aa242ec2568ccd2ed6338a339c3b501ee11dc36686cf2672435c00c83cd0ade362ca5e8b0e876b03dc1da84770d9a341a1dac477076a345a23bc47709c9134629b853312e100fe273803e88ef03dc336866508ee154401f84d1196a036436986472761134607b8551007e13443649823275e00641e6866d0cf219cc2b7866506f63a52268d45108ef03dc2a8842108eb00fc85d40f788ea139407b819719d103de27284770032343c2068cef196203dc0c78d7d29625214a6083431a1a45cc8158cd088ef134423b80f7031e60f2268c66d0cca1b4465a80f7031e0ed66ac83b51b1503de0cc80f7196e11de06c821081ef03dc33685ef0cf215bc2b886650da2477c1299263253a34bc22f80772906492c4d88dbc81ef03dc23accc71a4e093465a982281ef03dc23a818b19d111d6268870f08ee11d40d18cb786f617e4a2c827289a317e433686650da232d423a81a31bce09ca23ac0f70cda19942ab818f0da232d4c1e40f78bf203dc6638d27196a093413940f788ea1c3c07b847781b24e9a07bc0f7292e608a23ac0f7029e19b42b785710cca1b448ef825324c6119423b84751a8a01dc2684c1f85ba5ce2268c04f09a2307c659c1bb113103de336866501ee1b542ab819a81ef14fc2f785f901ee0cec0cd925f0aae492c65f40f79b2219e400c853f007a19b433d856f0ae215d433294590336155c36891df196a094c931846508ee3514ab080771966015c07b8c1f19f2013c6739457196e4b546db4cf9a29233e444c4d039b520062674d4971af932de00c8d031aa233a465b4de786f6520265fc17d073a0aec65f4d91a94a52ba677c019079a51f265fc0191b2232fc8fe8cee9bcb0934c0f4d1b8ac61b448d686d49a0708d41178d1a99a7334c681813519a1334e099813f19a5378e51597771479332e6658fa49bc328941c289fa803f00a400f802704c648ca6efc669217a53c26edc2472ec136a6203840d1b513766003800a9b7f1ad419348e78d4e133433084cf00aa27644734dad9b7e36b26ebc2331a39355606391ee85ef0bdc77a8efb05f23e9a17bcef505ee0bd477243678b3e35520f2c1e506ce2b7c29a8aec9b7f09f46df4dd59f4e3f1413f8e6e9ba7384c4754dd18066457c9354dcf899a01548b54413995e41ec209911729963452330c6610cce133a6e6c0d31b99370e35a8dc29b9b11546dd4dc989d613a40454dc58b7e30022e5c3870d3647ac94b45c98b92172a04fc09f170d370e091931522790b0e1618e9b057a3aaa6dfc2811ca90aee1c182ba9b77105423c4dafa04a12cc7804dad9f2a39726d5c41b1bf9258604089609a334c74a7c418183025aaa311c68d08fa60ba1afc39d209d026e21b941d0c46346404d867906be18024ccc999229518d614586348af70e3c2bd97669b431aac48686290dba10dc300826304be210c72f90c88bcf121429285e6830306048c345cf8d1e173c9344d99895e12d477f4d41978a35045bf409b809e015404d4d6f9ade14d42998be89adf2fc429b8c2c9adb5ebc2998535157d190e1c4864297231a743508b90991b15a414f820f065e0e14ac94c2f87120e1c54f4b6d8d42323222bcc2f15aa45c45b643f78d665b14a7783f708ad35a60c0915523cd140629a84290a01359ebc196a49acb4bfc86a43f18c4e0fc42e49586894b189c35284a49a0305249ed42bb87120aea436c47d1aa5140690b85011a0113fe32a838309fe4244892886c9aa70a8434690cc9a9f1ecc4eb4d49a03e406c2588efc9a87080cc084d418f5a2b92498c567126134f63428683175134b641b960e90db21b4b284d2b865e5f5a60cc2851831348e313960a86a70e3c1a94d218ce21b5268cc181288e4812399c733204d277634289dc9a2b1a9434794149a27110404e4d09865e0a7c1c296169a030e0c6b386f699f714c45fb4cf9837e0bc40dd401d87020072679c983202905ee33c866d02f50d4eb7b909b06a5337e4d8903099bb3fdc66e8f0682f719ec0bd923c99bb0be47d841c98bde072422c4ccf8d224404495c6710da5240e48185411255332e118823b1f35330e84a80c31c9932e664492e314b10c86125832080ff021c03f84789923)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16860d88ef3096220f20b3cdaf02ce05ac7f48d5b1b7a3bcc46081b11fa23fb473285431b9e1da439e85a11f3653ac0478e0a8b4338bc18885a11589373e0e5813916de062c7544dbd82ae059c0848db782663fa47548fed0a8656ec0e58e3b0ed21d4c84284ad096a27147ef493d927a1da26d9d0f91cc936be0648e0a9acb20ec88f4d4f9ab6050409f813302723f947e18ef31d52198e3d080e52be20c4c1848663098219b2339ce4711822dba15ac5432e3108161bc91bd040a353c531802904c24f3c0b582b50ce6366c6d791830dc211046b281a3266207248e0864703f641547659003205a0afc5054db1857e59ea6d7d183056a04240a79609010e32b473c86470db1366e1bc82b52306366cb0f810908de4bfa6cdc46f03ae0de41308277259e460a6a7d18306f209846a782769ad318fc14d42b5856a05bc930420586f2098499d8205227e09dc8c18d4f849218fc6524d39807e2eda693c49909bd307603181ca98374724843486d812603743b4876b0e7a1d4c3af8749298e20bc0af899b26ee1a844364c1986924a3a60bc0e305f60432606c83b054a34e25b2cb6503f5165630b820f0b29301e28d8a5497bf396417c8e3c978318a4ae58bc0974f106caee46bb8d76443a5b2c5132e292c96273800a959b148c2b24989a12632fa2c3c0dd093a03fa2bec051241506062be8ba703023074b608a52830326244ee857d174e294c5928181159a186c2c382612bf22d941b9869b285d2626529857d2ba62e9a0c0c181181a14cc6038acd14a615f45d3980f16ca45c4430871d02d626241a6858717bd06065298acd0c3615f45d38587131206046b48b651a4e0dac1bb869b13ba47b25efcb2513ba4e12318d261210642222bec57d16ca16e460e869b05462b342f6c36f268516e61b7857d0bda306c5668c192c82305a2bec5ed183636bc59282a514a615f42d785b907320cecb58913d001516e62be85af1b5e2c942f6871112f115f6529857d121a366c6a78c0c8afb15f46d7837b164915f660e8daf164a0cec2f68c1b0afa0a3c566457d9b5e2c9415282e903d617b460d83830b0e18c42dc88370c961f342be9257182d17b6acc8c1d0e1217b4529470192f24bdc96f85d327e117b61b79599183a18842c389890e02366c5b28c0d17ae42c460b8bdf159a159c214861d0bd936be150858706e24fdc42790c713ae2b326d4c19705d9353e5ef85870c9a2b32391d0c720ee0dbc29a97aa8c9b0dbc12c87230c9a1944b4e8d4e98332b345b291611831366e0b6956d159a306c40b851322ad0d5e1b7835684430dbc1108d9b0ffe177c8d891a09b43121c4b5907e87ef5b1402a83f69b3319441a74d31865e0dcc3439079077217648bd412d825a03bc6984d9386e61a1c05f486ba1321c7443589d69b231c2c9614d8b83ee33ba6c1c51706de492427c4d0f8a4a12148bb84d90a2a59ec25342a98552343a68dd3b91a3535f6150868706e24c1caa74d6b86ba460a1ffd2a12a220ffa68dc2bb1a3521be131886e9acb10fc3004d598a26421c0fd4d51826e0374417849926bd3526b3d8ece99c30dfc6704d458d0a1a0c6104d3f9c3a0f1c75b48d78d521a4465f93f881ef0f8c07b401faaba007caae88d70a66290a424c373109134c63d09425220134be1be91be9a4f0e1c1c48a9a9a430dcc3834d1b95520dfc55d4d17a08a40e424d8ebe9a270e1c5114d0f83ee0ba2686d4391691341e09c95289a070dbc1b98b129a0314c46ce4cf9a38a1054aaf91e12dcd33de5428817140533d63438a0a99df1a9c8af899899d318345884ce782624d323f8c7f11c15338e54c8a9d2e0e2a92670c36f1f3d33666a48d991b5d007e46b8a448007000c00f4cd38006344a668c0031a0133360018da096af000c5ab4bb580062ed2664c0031f3131ce0018c729077000c41d4cc78006513204ec003013932fe0019502996f000c70a4cb580064e62658c0031f4525f6001897c990f000c85c4c838006437a49fc003127d1426001850898a7000cba94c3f80064daa5f9c00321492e560018c3e9723000cb2c4b0f80065e2a562c0031b61298e001916293d3000cab349d9800643c24e3c00321ed26660018ce081eb000c07a49038006549a170c00305c10c16001830485c7000c171480d800654d23fdc00324451fbe00194648d77000c9ec467f8006336233dc0030d7503a600180e88cf3000c87d467380063dba300c0030c0119b6001867e8ccb184c5fe41218242373a2fcd13b2d6917de1e083e88bdf41dc2bd45c5901a54b221dc02b006210ec421457b929e5e6a2bac2a5064d15c630c8613158915be30697a7191115561c18a3489ff0d2c60544e58d0a5bd223bc6691a41116634c8a6286ab0dc41aa43b58c3615ea175c4d712050b6e1b784fe83cf19f40f341018dbe040204dc6e101350a363228d6484e30dbcb8b421186de0b6a03ec61100f9015e274805683db1a645c841c98abe50120bec6a9266905ee3308bf282e305043f741018a4205c207bc5310ff501f61c0912680af19844ec404582021c6a00cc0d90842472a001c5f700320f34222804500ae000c2aa80750cda19e4bf6901680af1394022819500fa015c0018055009e01d42f785f7307a191c22c8cac80fb015c2b1804480af139433686650da201142fc8195196a09d2001c0450bf2) (ReplayFast.packedGroup 6 0x8ac0078d5b1fa20b7473284751de606c47f68f1f102a3f94645898d02723aa44788e370e6e1cd43bb8d0b2999322e207840b1fb23f7c22a83c3098653fa4c6cf9b0096124a40ac14108221514a9444758102022404290f304a6092c7c18f9b01d63d347058fd101923fbc09982fb08ea3f94a69875902261f262588fec88eb0224007847516dd1cdea518e0a85bb03247cd804b1fde023c14194eb0e821e049f0821305e60bec2c68eaf1de601b47f281412eb103ae0408089010a43cc7cd82dd034e06a473280eb1c150b7629d80111de60204044808521e63e6c78f8901032206547548e0b1fd204c40488fed05ba13d47328161035e1d8c7e88757182d159665e8fec8a77004477980e301ba1f2478f43499d521014210841b082a3f947ec97871fbe04f41e08449095e0f949ae87d085af1a9c36a907b1029059e15f8fc881633c7c7f684f502c100460a3800f002206b4a0140619f9206547f44011801e1dcc73280111d52051c0288fd100c2059c0d28f1f1fda037c04981cf05ba3f241a4815f0ec61d943a587431ac23f0c058844708923f7c8a88dbb22fa605c1b28d1a8163024c99180b100be0a0cb3c8f9b0572542203cc147280501861798fd100223aa40078167034a048c78f8fed1162037c04982dd1f920d241d282d702be3f0c03087630eca0c443c087431f3601e414191752dc614ac55742dd9e3e024c06f81951c163fa427a81610e6e1d9216bc349074a057c7e1876506221d0ca758f9a802300440d68167828e040e007940280233f440088fc303220e947e440119ab6061478f80e5001e335c7e880110f42198c0c9819106123f947f48fc906c60d247f68541146d00460728cd71fa2061478f8fed0022048cb6f81932b363fa427a8c2f2c0500460d58e6501ca335c7e88e2f1f360a0c6388e0a801f0044779800f02063f9409e8ea901ca050c7e181411e9a4f040c882788207003c0088ef31ab6157c7a6813f02723f0c75480e50206003c2af8f4d027e3f0c0088ef302723aa40728f85223e0b745b74103898a02e626082e2801f148c0088ef30a7e356c0818fe5029615947a6800f1e3e3fb405c8e652e321da439e82d7036614ec9588163088e11247ef93ad29fe1acc1e4883b02ce0fd229dc0111de6003c78f82d703663f442b28f4d02063f947f6853f01723994b8c876910021cf406284ad23fe3f7c22480af071214f216bc0111de6040c7f2800f1e3e3fb42b28f4d0a7e02e473297190ed21cf407693d51fbe11240b1d5071c1502e60d882d6801f148c2b28f4d00223bcc7f4853f1fda13d400783171cca02e40db8fd10b4e072c3b4875f1002058c1c1853a8b4f36bc7a640b982063f940088ef30a7e15947a68523001e0c5c73281591ab6117405c400f8a463fa40818fe51fda13d40ac85651e9a0044779853f1ab6111c00780b91cca024cb8c84490ed23f7c3af93d501b6058205cc14b01a602e40139605221e442c0cd84c11ac9003e22381031fca003c27380111de6040c7f2814b0b4e04a401395708b4f004477981031fca034c0db842100a23df42b283f4801f111c2918fe902063f947f684f502b215947a680111de614fc73281bf01265c6422487691fbe1d7c3be84c3275a5fc40b0858d05e60c6c186800f1f36332c10a45658206157c7f2410380223bcc0818ea91bd615940e895f08acb148c0088ef302063aa426b85a68257108c6af410389ae148c2b281030a463fa424c84d700223bcc028853f1fda46b47f78411025612b48fd8d271e3e1fcc3f680ed118206943c2874924ca26347e882f31f3608cc07f800f27c20b5c732412b9fde104406b85231fd20044779853f13be3c7c99080df09ea47ec3a384af0ebe3f7c20a812b035636f2095c149285a04ac01783131915040e2918fe909323f0c67593211e3e37ac08182bf030e3f226f5c5231bcf135c2b24ceb9f8633ac7054dbda46e3992675c5231fd2126429f87510fea55fc3a4876b0e9a1de40088ef319d6018c06480c31a4e3d3473284ad035623d47f684af1fbd33ae7f780111de614fc0e58f4d0846051c06b91db1abe09347cd8f8305824c4a584c23f1a390086a488e0a802300446f385511fca3fb42588f4d026614fc3f88ea901ba42143a987690396018c01047f1831a1fc478f47c9830a3aa2008c53f0abe15647f68fe51fd204dc2588b091fb2125c20691f300221f22584cfed0abe3f9425885591fd22c246a88ea896132c241e1855f0ab233ac6de953099d73fb42af8fe5096204dc2ac8fe91cca061478f84f52ee12c267f6855f1fca15647f4853f1fbe10245848ea9030a3fb42af8fe50ab23fa408584cd09623c7c27a843f0a1a33aa6f4c1851e3d2c262588b089bcf3d347f48fed1c16049ca3a876a812b02549bc4dcf82663fa415a876b1b8254547054dbd9fd212b47f285a71de63fb42b281851e3e382c27a80912579169e88f814501ca01446ad856503a24a8c0c8910b0b4e20ea100c3db040222b2584c4991611294e7f48fe51fda294c77984b11c16032409387690ed61d4c6e0935b2911294e7f48fe50a8e16846ad80ed14a63aa43d095f1028a382c35a84ad019205c42048fdf098e20ec0844a53838a15942d08fe91fca151c24c8a52958b49047ef45a19c163f940a08fe90a8e03240e5876b1b823fb42d095151cc9)) (q (ReplayFast.packedGroup 6 0x3aa40a290f91fca065c0548e651fda01847a6854500423aa40a2804f0162034c0458405082a3f7c0dcc4af02e1065e03085a6804301847a68139015239947f681b11e3e065c7f285450041065e0548e650162052c87c40a9837202a478f80611e9a03140cb81b31de63fb4106818f03163fa47548e0b0a8656ec1e38e3b088e112401f8ac4841b01847a680a91e3e065c0d98ef30372031400782b5031a3aa4705808f0842083485d84ad2696421215ac0611e9a02a478f81971fda06cc6e78ef2832f02a478f80611e9a065c0c58b6e832f3aa415a876b1b8201840cb8f4c856b01847a6813901523c7c7f682b511062dba0dfc82f1d5106e67f680611e9a3f940a085452e321dac6e08197818a54647054163aab614f2054c06102c6056405481ba82c706e40b180611e9a356c0728197028204fc7f28fc3063a02e47c2419783723fb40b180e51ab6447c3488e0b032e0b4c7c287ef1b724d3a0cbc163037e065c106c0611c8d06fe0308f4d1fda3fa415a84930ed506e60ac80a900c206fa0b1c0611e9a3aa409c80df02c625147f6416383723bcc75480df00c23d3409c8163018a02c400796790572083499182dd0e7a0bc43b48fed1c8e072c2a28fe50692052c1e0c03f09e108360308f4d1d5204e40dc8ef3018a003c10681cb1fda11242a28fdf1fca105495242dd80c202c47e883f5050605247cd831106890836030876b1b821cdc7a641b99d52037c0308f4d027200e40ac81630126031402380a91aae042c0dc837d05ba1da43b5876f0e7a1d4c3af8749015a0d64075815f0c3a1a8443682a3041a09646b0879e85bb3aa406f80611e9a04e40b18093018a072c12a87410ec602b40af816105ba1d543a494ed188a59e216ec16304b218740ac80a900c2042c0dc837d01be3d3409c803901260314023835901d61a8415187bb13ca1d3410691350f3e1e2c1d9946e841b12b42238209041a465c38b840507be0efc1fd8fde84ab01847a68ea90272003c3a5875729da59e41ac80eb09b20ae419784ad05e63f947e18157094213c20b3c14f0c55058e0308f4d1a4a124c39f40eb82664c92030cfed016201847f281551b6601847f280111de602c407584b51fbe015420b923e81d701847f28421016248fc07580111de63c7c07180611fca003c02a8fdf0892058c3ac882f0d6e3aa47e190bb01d63c7c00781931fd2059427a8963135d03ae0d48fd1034e39940308fe502aa004477980b101ae1084390934101163f7c7cd84b505060bec4678791117d01860308f1f030a0734075406180223bcc25880e3095601843aa40eb83523f440d38e6500223bcc25884d701623aa406e80d70692022c9a0857d1f360a0c46740b1816200443a140b18782095475480eb02ce3f940a180b11e3e06a40d981b51e9a3bcc7f68e650962151406291e3210909560b380b11e3e09547a6818d0b4109560588de882cf382c12a816709860b743a1cef301623c7c075832d035206140c389871d5236c47e442dd84aa059c2618ef301623c7c075832d010a3d340648e47031e062c6db4167801e4eba058c25501d6022400780b105ba3d340088ef3026a059c0c98e0b1fd202443a190ff113611123a1c4ad269a13d47f642dd816203ac196800f038a0b720b3c00f1d524ebc256803f02ce5daa058c0eb1fca050c0588ef31c1600447a694910a7715147f640b181d63f940588f4d092603ac0588f4d0eaa22547f640b181c6050c03087550f92043a030cdc10ec2382ca8a8e65035e3f440088ef30a76056404880b11832018239dc09119791ade0088ef3026a043c23ac4b51fd90f06075832d07e90956075832d04aa0f0400884750d6e3c7a23ac0111e9a03ac09f8fe908ea15962a18fec88eb00440108f4c879f013401e84072a510f0612a8fdf07823d341e78f1f1de611d41ac87550927370439b44759de6003c25684b3275e3f921e7cef31fda3d340758135065a12d41e78e65036a0fd21e7cfe9018a0ad441e8e0a878303ac77981351fbe0cb41e08e65079e3c7c0d489871fda12d422481130eb2058e3a18162879f0f0412a8fe91fbe399404980eb1de604d42b243c181d63bcc09a82551fd23f7c19681af034e3fb44c38f1f096a038c08987550ec2382c058cf1f012202c212ac0eb08ea3d340088ef3026a382c01b8fdf065a022400784431fb2101c1e084931e3e038c39d80c31cca06bc7f68fd1096a2d0c69b8755088e1f146fe83cf04aa064cbc34255a75e09542ea86a70da51cee203804d0456003c8cb875929b6043c7f284ad275d124e07580111de604d4196822b034e06a473289871fda030c47c84492ab111d67058fdf009a03ac196822b001e071409f80c908863f6420389cf09263c7c0c6978705bb4ebc01f8e4681d73fb47e180eb1e9a382c064824b1f0600ec0408089010a43cc7cd804b04a63fbc11588151fca0b74207840b1fb23f7c1e1825304960224363959085bb08ac7e182531fde0204044808521e63e6c025824b1f0600ec0758f4d1c16032440a8fe505ba11d400787252a5237042a18fe90e6e3c7c0d9818d1de638cc75444759e9a019c099814102723bcc7f28ea911820c340db80e51fda3c7c4d9805b1cca12b47ef8eaf0e6e112439d83ea85bb03ac7a68e0b0192092c7c1803b0102022404290f31f36076c02582531fde) (q (ReplayFast.packedGroup 6 0x227cb7c8a5f02220dcc50882611b1609da088c17714d21c1c52340b1817229e41b0862d144a04441be89fb2f4602c45084111944a37844fd97a32526284205cc62d0dde1c4405c8a250c0a0604342889f02225cf442b881313f6583c2d78979040904460fd810382ee568a05cca7903021a1444f83872db6470c1b58513247207ea058c26106f229dc1be889f0d22497cb4687e302b205cc0fd8a692306483c13b8d8b13f6297c8818a790dfa1a8c312800b2712489c36840a781da4a8a030c585132e3322012c0e50252565405c40218042015473e80251ce6372c0c38e4300a238f40c88e310262065412a4021804a39cc0588e6d1c9a42540108c1f1c6100860288e3d01ba00e4099806105e6527cb3d810d057200843ac4061807202c473680551cfa014c72c80511c7a01c403983450572266cbb5874d0966375c73f86cf1d0900960538e4d004a06147218c8f1b9602c473680531cb2018415c82df26d2394a030d739004b02c473680551cfa014c72c80511c7a01c40118e3109ba394c03080252b023a142c7862b0b560dcc48a4025804a01d41ed8e3100a238f40298e5909ba394c0588e6d05a20dac3494061814e393408182b900c1040e0288e3d00a6396426e8e5302063cda030c0551cfa39ec20380511c7a04c44cd87470ea21f3c3fa80611cfe12cc24d84e080c3015473e80511c7a04c406e855f279a015473e8407016239b40298e5900c25fe474284ad0b1e17da081ce7b00a238f409880dd016239b402a8e7d0aee062c075c90b01fd029e0298e5900a238f409980a70206394c79b8dcb212a5ce47188111031e08cc0758e84831f015473e8e7b080e014471e80b11cda4f0c0c5c0611801044602a8e7d00a6396400285851d0a08cc20588528207040c71880a72e71040e0298e5900a2137471e40a7a12a0ae40288e3d014e38c44cd874d0e9200e409980551cfa014c72c80051bae3a140818e5302221c9402980eb1cb1044602a8e7d004a101c10641038572014471e80a71c62266c3a6877900a64c4c72c40a7857202c473680531cb20b7c72990951b964c4c3bb80a68043014471e8131016239b402a8e7d00a639640118dd71d0a0084367822d1cfe394c24d82b48043014c72c80551cfa014471e81311bae3a140588e6d000a465c20480208163014c0288e3d17be06fc08880b1020638c2058cdcb006e06fc02a8e7d004a0acc7268cc30162102c2038e851cf64d94a8f8e530aee01ec0c740b1837e014c0288e591c7a04d405880e30766390c0c58e728567372c0288e3d026a015473e81850326390c12ace810e763a0a088c2b90046095472981bf00a601445ef8e59046238f409a80551cfa00146e58037056638c408882bf0eb239cc137800f019623dc68e84071d0a0ad6ac08e7a85670ae4b9c4255837e014471e82c1057a38c47398191031639346e585f11c8508369b28e7a837f015473e80511c7a12d4741418f80a639640288e3d00de01cc5ef818f1c625ce415c94cd0eee1cd44c881b58536003a0c7c2c102074c2c08840eb845608bc00780d90c8a0a6a058c23105f2324a030c49b00431b3c73f40118096496a007cfed01d63aa40588fe500c23d340088ef30042003c258882f1aa21d547f487490312065478f8fc91ac231f47e140eb801e01847a6802101c30534a0140b180c23d340aa8021020501860758f1f038a03841598061036a3bca030c0611fca03ac78f80e1031a3aa42108e0b019200846a781c5001e063c7238157127a072c7f681bf095a12d42958fdf269e02c20dfc0dd021e51d43aa418f81d63c7c0c780e19fd215940758f1f00c23f942108e0b019200846a7800f1ab6072c0708ea902a2062c5b781bf1de64db441e41bf82a25344a7292711961038601080eb1e3e3fa40308fe50842071407c81a301c23bcc01f94e481c30dac70580c901c200846a781cb0ed61d243b4875301d63c7c0308fe5001e355c08580dd29fa24f408694891336127c0ab86a1053e3f0c4c3865f075a0d6c8d88351146d06d60308fe50042356c12a40eb80c23f94010800f1ab6382c0758151032e3bcc15a81b509e103ae70580611fca083477980eb084201847f2800f036a42ea075cfc31d52382c6d7820d1de6528439a81bf0eae03aa106c15900c23f940e2800f0296083415ac061276509560a586bd0d8e262458784c1187d0836278803f033106fe7c08734836b038c0108d4f095a12fa0cbc1512be21e84072911f2216130441d41718e8a4c8a030c02100c212b47f684b11de6151426b81c51c1605c478f90ab0566294a058c8f51cc9018626b8fed0a8a003c0108a5f00c2353c0e280a901623bcc0cb8f1f031e19ca0cbce0b02e300846a7949081631fc40df40a98eba1d4c3fa8769183a138a030cfed0042003c7f48a5302ca543c78f402180c23d340108ef301523f9470580c901623c7c2d08fed0a8a12c42218fd9081a05c2058c0611e9a382ca9b80611e9a382c064876b01523f940108ef3026614ec0e540a9832e01840548e65016243e40a8815707ea008477980a91cca01847a681b51e3e382ca5182550e69065e0108ef3015239940588d5b21f205440ab8ea91f86065ca5482f91f36083441784751fbd083606984551349065e0308f4d0ea61da46d780211de60184adc8f4c804302a473280b10042) (ReplayFast.packedGroup 6 0xdbc28c8b85266632a44278b01218e1a441a7829d17e624e4216836084070894a88837d0c5242dc08582bf121a1b7417682890aee1bfc28c830315720dbc1014303857e042c1128629216e0bb414497b710aa11fc34186ad121a1b74ae68965085a118410d811525720a7495783610d2219b2176cbc315c6304c1b7831d06050b461b782bdaeea1ba2144c2252a220df485b810b057e2434230801b04360a2455c8ad115ea37b4151836f0d0a11fc98d42898c52118421682bf044a54441be86ad0216243436e821b078e0ecc6a28bd11842318c151825908fe185c34f820f0b2e4ae41ee878d05110896486801b044a458408582bf057a2ee45d68bcb17a20b44b3b979e857b24341129161021615fc15e8adb16e6573461c42bd921a006c68c822522c2042c6a283f106fa0f1c31486dd08fa0af45c28aa717160dbc26c851b0c0e32a405c8e4116020a7407c842d08c21fdc17642bd88fa35148684225803634641be810b057e2434112836f07ae0af46198adb16e60c76bba9332857b1a141b7837d0c521b7423e90d1170a2a9c5c7851b26661a74654884f057a431c292966316fa0564b0c86fb06390f5e1b78b69184a2b44ae687ad05fe30843d9832f103a5cb4594431d86de1a1423e90d1170a2a9c5c784d90a364ccc34e8ca921a62154580829d0fc21a4498780f9057a14945be843705da1b34668967b06f63bfa176d101196a0bb215ec6850a364ccc42a87e1261e1fa4113d67b22ed08965a88ab9177204545d68bcb187a0b4426c847d041e1a1428d8c8d16261a8c85882250d9a432c9d7822705363e847cb83b707624a62112c691041e3edc112906322564a9c14e82bc8607006c623420385462bc43418607063a5d22085c10b092618a4101810b06de243436e8303159e2a6c3db884f218e116a181c6290036042c1b7890d0dba0d5c42790c70606116c550430382160d5c42790c710aa1fa43f086850c525e3c1be836f060611d42c6890d0c52111c36e842d07ae0d246718ccd04ae2a7c1a7896d0903195c687447586ae213c863836f0c521b7422d430382160d5c42790c710ae204c314820306de181448686dd0606116e8d0831d84ae0d22181caa32ce22a92101c10b121a18a436e8475051e4a0c1be86a322c20f1c24f820306de2a6c151842d08c20f5c300825704c60d3c18e91b1151a216caa74203851e0a2c1818aa503fe089c240829d0542245c5438203119a116a240c35710aa5aec1d98a9c86070d5c42790c710aa146c342828f06de0a8c67091a12556097412d830307662b62181c1590f3a1a7c95c830308f611fc2418481267e2344adf449f80360dbc302890d0b722a8457483570d0a0a8c42a92792572056423d847f267e2b7a249c36f0c0a124a23ac10b06de181423a8493ad4e1b9c3288d6713ad11d608586292f1e0df400d8475121a1b74216860104ae5b5c1b78ded1912213c863834f23421944552860b017d11d6486916088b7118418e441d8a4643621fac691239e19b21ebc25f0c01086eb83916507f20fc410d934102323e321e3c04f00aa5ff21d9c42d08c244bc0ff826304be372486043618c02098c20e4225ac2e5994112431d8b9e1a3c93d87f704060f5c01991cf01d20bb2184c69f051e21742ca881b0bbe34b216ec6a325da002c36b410b85ba14fc68c837d057e243431486dd0612042c18e8a89152e230c5578687053e4e1c350885506b62ac421b8ab7091a123c23d886f16da44bc55a435b8a2e179a1a4c42d0c01042e858890d216e042c18ec611051e0c746c98afa863b1814bd183b3160d042e256844715122a5c5568ab10d0e0a7c197938708fe21543ce9305022a59cc8b283f90d92081c266810b05f90c268588349216e0b7418486050d460afc486835b06c20c741d9d7a127d50d8685886c92d5a23ec69e435b895a18142238a97155a2ac434293eb08fe21543f0835b09ae00fc36486cd094e59cc07c8a9325710d6e556868511861a441ad846106c2182c8a385af0b621b5c55a85cf0fed0d8646184ad088e0454b3983f90b920464266435b91860a2c1bd97c504ea07dc13190c086930b7418486050d460afc005831d27d6215c4098bcf155e18149f588550fc21a14b9383cd261e03e423e890d152e1a84461837b24f62ad46c7829d08c2440422d87f6863b2ab4308828f128e1a44230831d0b5e1b5c3fb83f10b9e04542d88ba8863b251c8a381051a790c2615f85170a365b5c5d242dd857e006c55981810d0a5ab428997310ae50b46838852517850afe31488b4857b36a417442b58d1a5ae2159c50d210e17ccae542558c4227620efc6df00062d5a0c7c36f06e6324412a88f306d6077cbf3818e84ab147c1b581d11145077e106836b0a4210c40ef863f2e3d08361b788f283bf21340b68c90837f160c336418fabba106c9cb8cad2e86077a0c5c309099d044635d84c5255102e6be586e6816302c451b89fb0172062c0888a11113e55b453b9641020a29ca088d2eb2362216c9c38110831727ec0588381146d02e60588a3713f629e41c780b914221b9434c8a5f1952144c0c3d59b03f502e653c89fb03021a140588a3719362314512860706f60cec152925714e502c605c837901620446ab68a76817329e408880b914ed0446318817714d229e40c0851906f205dc53481730302)))) (q (q (ReplayFast.packedGroup 6 0x1edc1914353870e34c4197829f0d360dcc343861322ce32142e5886310c21e5c3ce871d266e0b2490c9105064708d40ed898085b70154484892f0d0e0dcc1c391c3139a237c4e588d9064647a4450429180a607041488889070e34c4145918311210a46011888480a7008c354829100a623cc1c9888480a71aa4029829106a6070437783c70726255c16d916710c21c74882894687270e4c2b243c78522007cade889086a704542b2839311490a460298023003e0704148829b06a6272c4b38211134e44a44dc43538382008c029829b05421a1c1a3820d03b10a6e059888d12290a460118347041a07044428687054222940ecc6972e99014e037805500a601d4ace88df0353189c23c40b39212146c47e402388b6008c05982bb038102ce0d480b306f609d403780731ad102ce0d480230382076403880b283b3076434d82a30bda23644a7851b11950766497821113b224b20d4c02303821bbc029804f06f60aec1ce81a9124622fc1b790151f4e39bc5ac827f1f8906a60e0869b0046095c2fa82bb00e202cc1b782a3218a4d0c30988e081670704bfb8575022a4c4441c963f12b501c602a80532581008eae8801f80e2007c01181771c1d008e011801f2fee01c2011c01f00e205640e0806f00aa013c03a838303520a6c98091b110d2459c0ec802308f210b4059402380aa008c1f8859505221f944b389a28537242428b888502da24120ecc9cb0a2e26e40b688a483530dec038851303820e0c1a3801f02b21bbc027827106de383c0b6959b0742275422389d2803f01c400f81a90a32127c4bf41a988ba0154028958302b207044d084bf02ee27540ec401f88ba06a40b58177095a05640e086ef003e0a6c17fc48312e10a6e0e0914b10ca218440987f9053650f444e429b8bba10a423789bd2d4a23520d4c29b08ba12fc25681c113aa05640d4429b8382056422e84d104e2254c4b9894083b309c44a641a984e22242038c07100de0154028829b030a062417f8353035207240ec84cd0ac610e444c435380aa013c0288e1f1d7a4124782903d1cea023c06180dd026212d4224932f01590bfe0e0895502d61bbc16dc3890afd0a6e0e0829b12aa0a6c0e086ef05b622740bb852107420154027805120923c1481e8e75096a112444c90a111250b6e14d815903820b6c058895f112d0b6e02a805105b6560c44c42db83821a642428d9f0df21834449846511550a6e0ac81c100aa0144b00816d02d60df414d941f12a613344a68699090a367c37c88710c1a25044ab846512c90a6eb00816d02b2070416d837d06de23541a9864b0cae49da0e0c1c108ea0f1c14d82ff08be1c440e042ff85360bfc4e881c100de01d44bd84790c8e14ecab985210b2114ee4bd89c30a4e014c027918311d225a41c0836f07ae32a4602837b0a750f1e14d895c85ff01bc02a807513ce14f446f844708f10a6e0e0870b0e1201bc03a83c708f1083e3148a62838307042cb846f05fe01bc039829b230506d60398071068a014c0da89e31272246c4728373065e083c1bc8f9c836b01cc0388345036a0de445b88bf06e6169a17fc46f0b560dac1bd85a90d5616b44f1893912ca246c19782ff11c916b623785ab06f616a40398071068a013c01081b518e222dc45f832f1c2d16ae23785a90d56014c2d589e3127223944b2820f06de3eb22d5c1b5117e230c1bf836f164a405420e839a8b535b7444081b51155169e02980511e0616867d682f91fe908361b9820c8567147c159445b8d52116a2cbc99d038201c40378055009e01cc03a8021115e12fc4e1851908ba148c4bd905d089241a22cac05500a616a22c8c99d13a201544d597f907c6136482d41c1838201bc03a90b12ada11e221cc05500a219da0e0c9d10b4226740e08595135507064ce85a113a2165c4e1851700a601cc03a81c10872278494a884f23025b3c4bd916508be175a21cc9d10b2e270c28b85a1038216bc4ce868500aa41740288f1300a63ee402780210b4e419421c86cf0a7a1734801859113d604d417c8e6b228d169e26b857c83830154029958d0382279a2d0c5ab0b5a247c4e889eb088618144ce93eb10ae168440992c50b4e16bcbb989e68b5b27442cb89c30a2e1a1c2d085a713ce16ac4f584432e7a18143058857102618bc2d78c008b5716842d58443180116ae2e685a08b5316f42d445a7888637122d0c9d10b2e270c28b89e10c0e4a5442b884f102646044ce96cf12f6117c4f596710a79165e29089d12dc226ac4ce8595aff246d22bfc8e90706230a22dc05300a2116a2bac1153006248a2b2c2ad12b10d6e9c38687053e0d6a23ac70b08e914f602a805312f6279c31392c08a77247c47983b5116d138644b9285113913762d79564897f013c02881d12ed1127e02a80512b05120eb7c896e88eb0d2c4ce445b867615d21f8c05500a6187cace41b58c5a01bc039828f03690f5e21486510cba149c6c143b38a4e47c218ed6a513d90c0e0cf872f03450bb635886270b5a4bb42129165048e0bb4bab814b08c2022a176d2ed084a459412386b10c4e16b4176808b007e036487c957904e90bb62608f8c85d74bb48b282470afa046c63442bf8c5a080a144c2eb1fc23f8c2a18f44844b55b4101c2bf121a18a436e86ef021608948c79511216e0df41018b51154e2da45be834b04b2) (q (ReplayFast.packedGroup 6 0xdbc2bb86890c0e1bb442784a70b5a1c4442d87bf10b21c7c86388550f2e1f8442b881308fe159cb208a9505424a2407d80430d2a05640ad815d02f638742548c71014a03e4739873503321d5c0e281ab234e043c781417b8f121c441b785c915ba001c0bd80b31552097c28a45c98a4a42fa0bdc123000e05ea2d6c6070b5a59045768d97159116b66018d9718c1129e28c836f0dda213c863918110aa1f840e8852308ba0d2c25380f903360564021963505422c7a253c51908fe379c25345798172146467b4043ac9a010a254c4a9059615e40f5863504f102e61028baf16561a2c303837105422b4c1c080b88a2b0dfc217c32f2c7103ee19980fb085d13561bc95ce86cb070c0de80cf017505a626a8169188d099e133817306c9135629480b08577121c0ba801e8433145c5ea410b85762ae43588ab3155a042c42785c882172ab428a8219155e1a9c4f8810b0b5a2ac2085d07723021ac45598aad0a360aec55c8219155e042c55d85292dfa466c26a8aaa8a2b27c415d8ab904322abc3588ab302162aec28a91af022a1a5c5a790b7156114563588ab30a36042c55d8a8904322abc55596e11a422ac215dc219155e0aecb708ab0857714543588ab302162aec2948aad19d2086455789f102162aec1be87030575145654486b11566042c55d85290a2a0864557860522ba1a1c5558c9f0d361a5c08a882d152d145610c8aaf0d622acc289959b15621454556421982162aec3588ab30a5a1a6410c8ab90c0a4654430871d27d62ab210cc10b15761ac45598219211a2ac429089f10d622acc0858abb04324234558816d2cda2ab455597330b910866343868304311ac64f8810b0d622abc55d8aad2df2591455846b188ba2aac0858abb08de2ae430295c3156214d46ce8aac8d570dcc57745c9a20a5e7c10cca892b2e2ad2085c2191556172455c810b13e1172610c845f15550866ab68aad0b922acc55c8b250d56213c8c085c915661c2c223821915621a8cae48aaf13e25b7c9458acd035a015cb7346ab84322ac455c86050a324fa22e4c21915622ab4b6787fd10b255b4a828ab8843327c4ab68ab90b92042c555821915591726b7089f12ada2ae400585c915650866ab68ab92dc231ec55741f5843207d2350c82d14e91a7e12f96268d2701c40cc468d861622b2070c19f01c20682181c1d1060519de04d865e864309041904313854a1a44af88cbf06264402339c33703fa22b232fc6b51075182e4158b448be3136c05945eda2ca4bb4416912b1bb609da2f3d70515c5175e04d88d28b9703a408445c98e1610722ddc70b0b73139c20e45ad82da15922d5c3772c35165e0f59115110e57a22cad5d701350ed62cb859518260ed4ab68c148b2b16ac2ca45a786de21aa1dac5ab174a0dbc1da85a68b57164452845a989c2605a2d3c8c51595165e2cb846f1825165e1918595974a2b2c30283812c825704607810516450c8e1918d9a8b230984be8820485d70fe417682eb09990ed63038c0f076a213c83b8a51218e04145918591174a236c565459186f22b2c8c2917116c50ed60c087b7181e041459182051ff22e9460982a108be2f7429783b51595044e09991e302250bb61fc82ec8aff052c22d457d8c365e722bac0e92cc10fd60a092fa803f007c1fa4361803e0d820efc01f03bd081600f82048acb007c6d04563803e21ba2a5c01f19dd14f600f8d6a8a77007c6c5443b803e10ea155c01f0555006600f801889c3007c8a844db803e3722269c01f1ba10a3600f828c89a3007cb9b44bf803e1fda158c01f0561127e00f880e85ab007c16a435d803e0d720f3c01f03cd120e00f90e888f3007c5d54475803e31a2232c01f1a51116e00f8d4a887b007c4dd4433803e10ca21cc01f09a50fc600f8cfe878f007c9294393803e25aa1adc01f247d0d4e00f843c869b007c91d4323803e26a2180c01f17ad0bfe00f923085b7007c91442c9803e488214dc01f06990a4600f920e841b007c2dd41d9803e32820e0c01f240106ee00f91f8820b007c0824101803e04020dac01f237906a600f90d48167007c860409b803e457a045c01f22a501d600f8f7c80e7007c4da4071803e1dd2037c01f1099015600f88428067007c0194053803e022a028c01f0c42483a027c6a106b5008e26d81c70a9500863019670803f014c011801f0042013c0e88898809f013c0288cb28043013c011806f0042014c29f801f00aa0144266855f0aa206ec0b28897113a14647978f7725f23c4a037c55d0af9014e0e080530046014400f804f00de06ec34c944309c101be0e080530a6e008c2af856300aa0144833967f20bd014e011845d00a60bfc0e040538046007c28f966d1126013c02881d10375008e01181c100a601bc03883470536083434389950542076449a407180de008c03980530382007c03a891511e623b405986e100e20e1c988890f19ca173493082611f6610fc04e40758382008c029829105b601bc00f868706e6026c49189350c261a5c038845f124a14bc3e3942f125a17742908165282624a2038c06f00a6008c0e086ef0e2206d2037c06f00aa01d446f81a900e1026e1b9868703821a6c1c391c31a620d4c16492971016182430c852900e225d44dc89e301360452164c32f053e0dcc343886310c21e5c3ce871d266e0b241809219220a) (ReplayFast.packedGroup 6 0xf562a3831f888635fa08dc14b0afe06a411582491b0a046c68f4077849e01da18dc41b063612b418f841f082236140d4811907a9107e02c84e287ab32ec02c8c6b00d210246bc83c30b320f5468f81f121c61dacb8c89e919450f561e18599087e314a18fc7f3100a09a41468d84863712b406c8059028a13440d480531aba361411582491a3e046c6bd83198822171413442838ada15ac09480db0e2659f2116c5a503e1046e01d85690ace04bc1ea8d4d0fad019608d8d33063605240328233045e36140d48d4680cb01946ba831b045a092c1418d4700ef106c06c807685070c6c116824b00ca35d41868d710836476c1d78d04845b0bcc2b68569023634cc10a877f21c6159c2fd8d1e842f438c6e08567124231fa0a1c5b71b09019618d811b1a66019465d80e5063208b49e08d1e80cb01946bd840d06360c346b8811b1a660bcc02c856d0ad2126c0df87cb0f721e143a88215042e08bc1418d4719460344ac781428637046c69980651af60bcc2b685691aba08c410a877f0f8a0c6c65d831f1aea0eb620681be863f357408d8d3304620bcc2b68569042a1dfc871831b197607c468f92e700ca35ec3c3882904d2361420f85852b0200c41ed41f18ada159c16081f0863701946bd8d5d05e615b42b4811b1a6608c410a8787105209a46c28c6b063235d488f8061915a1aa4030431985e615b42b4811b1a6608543bf87c50efa012c0328d7b00b215ac2b3803d081a1c6c1e984971afe064c2b042698ad2159c11f84110b6d046e18d8d71062235740328d7b05e601642b485670236361411f84110b6e208c41487c50f560cd41d683ab057234146a3911f028e03541218cbb00a606fc20d8d74837f15ac2b3849b07a5046e18d8d710622357425381bf023606a20dfc1bf0622357418f831905e60164635856d0ace09a4336883b0b06447c68f8cbb058207c487187a5066909a618f831918d6199c078842304d235e420c89928847091c21191db0ac33414284c0c918fd09a60328d7b081201340df83111aba0164635856d0ace321c4568d1f223e00ec65d872505824d120dfc3111aba08dc68f81bf18d608ec6a381dd0b36199c18d831f04d21422032cc6b00ca158469983111aba06fc11f8237047603c46c28d1f190e351a2b0c065046208cc16fcd5d0d9e3612032c065197600e40a582f300b215b42b482df1a66012c10a877d0ed2158468285790b92328c062871b080a13c429f80592e3117262bc856100ca53ec0a5819d0b5b10849b945798ac20bcc2b6856905be34cc10a87870fb201942b584ad0246130c6c08d7907da111c2248ca324b206622b0c2f30ada15a416f8d33042a1e1c3ec856b0ac212b409184c31b0235e41f684470892491c651456185e615b42b482df1a6608543bf804b00ca32ec01c856b13be33b406f8715011a024c9eb8ca285bf0c4418d8d5d1ae2052c1d582de895313d41da44a78756351a248c24300e50f562618d79009a0164097840b2a550eee1d68d5c85bf351c121845a837f31ac118823f046e34cc6c28d1f06320c7c0df4143a6c633b2097c56b0ad212b42618d7908160fa2053c56b0ace0f52032d11f025e01946ae82f300b215b42b482b9014e34cc3d18214814f019445680a71a0a3604072819318d60c7c0ee883b038213042488c7f19e20f246518c6d1af104be0328d5d029608ac11d845b1a8d029e88f8065115a35740a583b71a8e092422d4065861a0c449c1911e80b315b42b4806500b2341409c813f026632ec6ae8cd5014e0bcc188911f1a664d5c16f40a780b234140998cd5027232ec09f8d5d028235ec0978c6b004901661dd805900ce335409881851975019e0d280a680b30eec02f80670ad633b402c8d5d028604ec09a8d7b197633543d089b31b0206ac25684c3194635e40b8c44902e1016602c8c7e80bb15a42b385b680b333b42538cbb027a35ec3678d8501be017402c806700ca15b42b585690ace024438a88230b6d129e1dd805f00ba0164097856d0ad631fc04884a70952335407187130e62028a254cc7f0f42039466b81ab1ae2328c92e92cb1a8d129e02f806505be1ddc39a84a885bf15b42b382de8777017c032856d0ad20bcc1dd8d7b027a04dc0a18cbb19aa35740c2831119da34cc10a877f1b8212a216fc2b905be129a254d4a118fd0eee1dd8cd5026232ec02f805d00b215b42b5818519da31fc07180910e261cc4a5044a783e2347a1ddc3bb024607442b043bb85e6017402c80650ada15ac2b483bb1946129c06d80ed01ca33b465d809302761c546ae877f0622085469944a785e6019c032812f18d615b42b58569285a4f5488584ad098235e441d83e90fae1e1410a84a68777019c032812f18d615ac2b480cf1a2250b49ea910b095a13046bc883b07d21f5c3c283bb094f34cc1888d5d223e04ec65d43bb8ada15a410a82f3016e009c88743338c961944a0c8832817302e4611417b8666071c1dd415da63e07c20adc49926ed010e021846f014b010c22f80b90a325edc23f884f2302029486385670c0e056c10288e31741056e427918110ae5b3c102884b1799029659f83b3163d010e02180a5040a2f62052c603014a010c9c388571026081407dd6a50215029602182051629010e2bb80b90d12181c28c836f0dda213c8638579094e182cb208aed0a32))) (q (ReplayFast.packedGroup 6 0x1ee43a8800119aa005465d80dd093656d200ac03d0f86020467680651a0a1f143f68059002a06346bf854723ed02060008cd5009215b42b58080802b1f0c01e800119aa01242b6856b092e35fc0c680148103038c08d871280cb1f0c01e8065010235ec24d8047197502060aa87cb0f0a02143e187cf100a000466a85690ace035c210855f00a6405c11584ad0b6e0f846c28d7909c2357c0404085800233542b4840d081e101c6bd8d851af2055406b812b09c2020687680779a66357443e8d1e80cb1ee43a8800119aa01949bb8cba80cb1f0c01e804780023354024856d0ad6061400acc7f19da02440718712800301642b5856700ca00046ba80771b02005465d80e5136612b40238d7900b635ec206808507a61f143f684df0a820202042c0151976039403280471af2016c6bd8077000235d424b8081832635fa023c07700ca005465d87a10356328c4d984ad1b02019c67680011aea15ac2038171018631fa00ac06500ee019c6768147000235d401e856d0ad6037c04081ab1946011c04987130f860eb46bd80a7093a35fc2d680011aea15ac01e806500ee019c67680df010206ac65180470ada024c38987c3075a35ec00a87d90ad212b426183e11af10206032807700ce33b406f80011aea01642b4930d095a02043e883e11af2130c6bd849b27560eb2040c06500ee019c67680df000235d401e856d0ad61f141d68d7b098635e4026811b0e2901de6c08077010234140328c6b0a8a35ec6c4814b120604a203bc08100ee34140008d7500ca15ac2b48567095a047c6c085451af6016c042408180ee01940758ced036635c46c080b7197626cc0a484ad010235e205bc07701d633b40d88ca3000235d405b8d7b081a341402c81bf0f8a1dacb8c40eb800235d405b8d7b081a34140758cbb093606fc9d094ec81d700046ba80b71af6103403b806500b215a44d984ad025e328c0db8d7101d6052603289b31a0a31ac88f86910fde0b4c1dd412f80ca26cc2568d81000235d405b8d7b081a341401e805918d615b42b58567008e031488f82b90d2205c46bc84c9098e1fbc66482d31a3e357411b815c81d7138c6bc87eb0f9e17da05bc14b00ca02dc9588ced1a0a26cc65d812901b600bc03b80011aea01640758d792fe2105c2238317194606dc6b8817907fe346a075c0590ace03ac24e85ad1afd02de0008d750ad615a42b384ad098602166bc84070bee1f443e283d0810300046ba84070ad217dc3e0880300ee34140d881b3194635c4224816280ef341403287a100ee02046bd94d1016215440ce408180ee01943d08cbb000235d402c840d093606fc3e287b90fda1d4426f94ed095a45e4676407780ee35ec2a28d8080ef0194635831b221d000603b8d4700ca106c0008d7b010234148ed8067045633b404281ad035635c46518281018e024c05587410f821ddc3c080b71a66091412082471aba347c6c281f1025e26cc65d408580ce1e8422181a0810300046bd8065038a0204a6887a1033102060408d810a860c7a040c0771a8e03340008d7b0296019402c8c6b0ada159c0408cbb01ca26ccaca84c1004a447c6ae82b9199208ec0e587711a3d02060408d79009a01dc6a380cd000235ec0a5806500b200e40e587690f9e1df46c0808525620a0c676811b812231fa042c14b0ad615a4256812f07d20fb46c28069089202dc6518d33048e43e2040c0011af6052c26189c4800301dc6a3811b1a0a00dc000808102920212022c56b0ad21024022408180ca1e848e38198800300046c2841100ee351c11e808102363414066841b042a35e41e18d810a8a084c08c805301a6328c023881484270164a988ca3008e54a2000c11b1a0a01dc6a3806518d6084c0008d3303c635e401b8215047608d46ae8d1f03ba1d3c2ce8c82842b013406680590ad615a438d87cf07d212bc6c04037806e31fa0f1c3c30b32078a000c22f0001084e03b8d4702363414066806500b231ac03484091af20f0c2cc8d810a8a078c69980b70efa59f20f1d5210b3e078c2278600816f15b42b48212810301dc6a3811b1a0a020405b8d8504a60212109c21304fa09fc6b881b7194502de1158411000234cc1228085876e3572000c0cd00b2000465181b7075e35c2000c04b0ada15a413f82130efa1e0438d8741000202aa040c22b010a020408d8d05083601dc6a380650ada15ac8e381250f4233b401380db1976085401c8d5d08ca43cc6c28d330822012c05b88a71946024c389411b883601dc6a3806500b215b42b5814723b6019c06b822b19da046c95187a1004e036c65d8039042a357423290f31b0a34cc208804b016e328c063809310bd085665d80270ad2159c10a8d85049a04ac68f8d3305824e0413f80b71945085665d8ced04d2208c3a49321063d046e032806719da08ac0a380771a8e15b42b481ad035635c465180c70502531c3a087810fa6084c699824518de35741348d8480ef01942b685690836036403b8d5d045a34140a391db035247d411582491b0a34cc68f811b1af609a441088230efa438c10a81f105ea32ec6b881ad0f41046e0a3806518d6046c094831b92063622116c0771aba019418d89b319760f546bd857f1bba08ac1248ced045a347a1eac065063626cc65d805907aa110c6bf849918fe032469a431b80ee357408d8d7b0636) (q (ReplayFast.packedGroup 6 0x40c40099027006e156481680591d6e05640b284f5028e3634106846b223e0ed40e8849700e61e8480c83c5066e080202cc15902ca019a01bc013204e40c44ef8f23006e50b4af880f11d6e01642ac902d210e019e24c84a880b301e401bc9df1e46004c8139031035606b47399015012600dc02c80671c3902ae04987410ec6541c293816080cf030c75b80df0126019c3a08763298e0e040af4067a04e3adc09e874b011203fa02ccf231d6e037c816932109ea552a01bc1ad13be004c813903104a226cc0239175202a15040e896e280270054009811f0391004e21091db01ae02dc0338f23002a131426184ad028e40c409281ab035a39cc80a80a700263adc0c9902d02ca13d402c901520423fd4032843d23ea514c8198fad05ea163c5bd40139ce6024c06b8421204203e401b800f0502031c05580130e82102c3a5903309c209347fa94d91f1500de810824f087a0b9c8fa803728a63fd48198fad0f5e0bd457f4013807239cc049822b009a02b40b8874100261ca409d8ff504a6093c12290331b5a27047d640b7802a048c0e440a7a062111c22497f1204101ceaf880730f4102160428fc8812b105c36786bd19a20c4461f83c926f5023e1db800e8113110cb764085835240ca040cf8b1992447a03bc0c91c3901ce32f911e80d3110c80c40658756003a02cc24b00b1018e2a28409037101867af8ff5027e00e439287490e361d4c0a58f0301ba266c7818f5f1fea04fc197810c80bb06bc0d390151e460bec60b8783122501667c582451f5a076c025825320660224038800f007606147918e1d0122331439a87310eee209cac585fb057240642bb911f1e06038c38983bf07b5011e0c9902c808b102420690210786406201bc24900e50056210855f202d00060008cd5008a32ec06e80371af6029c2558755000233540228cbb0e9200dc6bd80151aea056c18f4037808a00dc00a80bd1ae900de0238037194601746bc8c7f002a35d40008cd500b255442218ced1afe1cec6c0404780ba35e40008cd5008a32ec2b58569088e360425a83ed0fb21d7441740378ad615b40008cd5008a32ec06e8037009231fc04787150eaa1cfc389805d1af20164023882f29521e9c1ef82f311f20824699912b1a3e020411b80b71a8d011e0008cd5008a32ec06e80370092011c63f405d98fe000466a80451976037401b80151aea01242b6856b07860174a7f84ad00c2328c04791d880c3018c00a8d75078631fc6c0805d29fe12b422180611afd018e63f80151aea017463580c90196030c6828d47194610fc38293610ff501860228cbb0002335402c882f107a1d540938dc11a0a5284aa88cec80bb000466a80451976037401b8049088e115465180478186023c042404598fe017403180151aea00dc0008cd5008a36142058d79088635fc6c080610e623704023876b024e3412030c0a32a2a0244651809519d90116032804480bb0184022803700023354024805900d21df403b8d4701961c9c402805d00ca361202ec06100b901de0228151002a35d420d800119aa15a400c80d908b647d4124807680d3018402280370002335402480590ad2159c410871b0192032c6828d47087a050a030c0151aea01140a8822b08b6351c11d823d046a35746c28d1f0b0a241a022c0151aea35ec63f831f0a2600546ba80451a3e018412580ea80c3144c0228d1f022600546ba800119aa31ac2b685691aba039c08d8d8526ca161401883c507860b6441f874f1af219b4030840900d216743eb8d330f0a207a08dc0a7006e016418c82690a8e20840238d0481cf00dc00a8d7500023354024856d0ad600bc06d80e726ca33b46c280910e3209a2089c0151aea31ac11580eb1aba08fc11d82311b0a351c6999365005e321a075c14f2782039ca8d819e808b00546ba841b008a08d411b8d471aba03642684045808a151c682818501d633b2022c0a700b201146c2841106323574a968037002a35d420d800119aa012402c919711ee03042688d46808b00dc00a8d7500023354024856d0ad615a408d8d5d008a341406b814d030a31bc6768d3301c60244b37887c808b029c01b80151aea000466a804900b231ac0648045022635e417982f903c634ca08dc0151aea106c02c814f09c20fc40d48d050182351c0e582170ed503ae053803700023354024856d0ad6038c048965e814f000466a84b11b0102162b6856b24a101a62b5856909660fa200ac01500d235ec2b58567081a0f42034c5670ad600540328d85081e0f42032c6c91b1100563e587c30f721e1439e8751002a1014034840d081e101c6bd8d851af201946a380851976029c0698ca318fe1e9ca83827f088e34ccac2803106cd02163a98084814f000466a856d0ad205441f88d5f1aba207c699408580023354a54899b065e1b3c6ae4065802a101c6bc840f1b0a10346bd87b90ea21f0c39e800119aa01640d4864502a232ec2c38d7f0aa239e46e6844718fe541c651401580ca3414284803d0f7200546bd800119aa012402c806b010a02046a340858002335402480590f7200f4035822b002a35ec0428cbb02a2116a042c03d0f7200546bd87c30ea6000466a804900b2021403580811a8e029c05bc0191ab9029e0008cd529520bcc11b82311a3e4824699408580ca1582040c23b047a0b7a00ac0651a0a) (ReplayFast.packedGroup 6 0x38747af80c90842002475b80051e0636342d690bb1fea0094819801313b60edcb3d842d08a6003c62987ae804b3fd40048eb7000a3c0c024840f047e018200fcf5f01920014781842100123adc06e8131007212d4a44875921763fd47238b09051a40ca006c01503460026004800d001238740488193205a00940028f0301c60114398875f003d01160028f030146017c065810d021e3f243998009000a3c0c210801909221682012c009008e1d543b08e1d000a3c0c0718091003f058427a903080235454739400d830a3c8a004cf5f000a3c0c81880090a7e150c2a2902d204e10840c6815109e23c8c25683590eaa54dc70e40099ebe01dc0028f030266072c3b4876b0ea63704006810d0012028c70e400d801a00442569031000a3c0c25a9021003e3d7c099807703961dbc02480252a52001478180491b1a004c819823f11763fd47c5880d2781007e0a8803d003d00960a880132066103c00fc9c52031004e17980051e061b3c87785a0802300147818f5f026601dc0e5883d1c3900360028733204e3d7c81880051e0604cc05484ab06b20024791818d205a387409380c926921daa002c00d000a2b3400f80110301003600f8011001a004c0028f5f0296009495489b31bba04a475b8f2301b604e418b94c91ce603340db8fc9202a00644c14025803e004401284ed0301009600f800d000a3d7c6c6802506221b3c03a86c706763eb481980c1012a447c025823320423adc20580391a0d0096354801f002200340028f5f1fea0edc7e480250d221a3c88f8eb700ee4444a6487af01be3a2c7008f22804b052c219401f801a00147af801f2061004600680051ebe40c4008801f8a8615148169027029616b2008c00d004a409c0a59517004a409c0228025204e00147af80770022007c4bc911f1d6e04e40e587690ed61cf43a4804d00b20f0c80c849d0aa240b202cd3d5001a004ca7f8bc907ee023405a80ad1ce501360028f5f1d6e04e44bc86a9082e00346c6802f01b603bc078811d26f603f446980850099007e0a5800d000a3d7c6c689b31bba04a4bf8806d1d6e3c8c017802701de03c433d86270d4a348ca2f88d327ba007c026d1150f5d004681080051ebe01dc01290270aa20114819840b002204e40398eb712f2447a022c14b000a01347af4011804a409c00680051ebe072c3b680111366377402c4011829600147af804d206625e488f8eb7007243940088ff506223eb2012c4d7001a009401b8eb6804b26cc96f911e801b3634012800d20421324263804500ce5bb488f80e50d220b8c36a4067a06200147af8025204e15140338180808b003481084c7099200140128d8d0886067c0d180ed05c60b5a006c0051ebe009481381412062151425680130812138c3f587ed0f9e37041f2800d1ebe147470e40258986408426084c5095a00147af903100f202040228543205a02240918077004a101c0344025829600147af80252066013636781a924550096210804d0296004c0028f5f1b1a01ac7fa802500323adc007823d114e437439e8b6f015a06dc739406b847e013400980051ebe01ac1db87d91f920fac06c91f50b1e3eb2044c0051b1a065c04494d1033102266c684c1029600147af8421010a3fd40cb84c50986408432f80890d8640cc1db8fc90afe03648fa945304923eb43d7858f142902260a580051ebe10cc04740858d8e30fc0884081800a3d7c6c6813f027201cc7fa8eb70246198a022c0051ebe01dc0a58013000a3d7c0408067098640840588f23062e39cc87c822b008a0f3c034902c8103019c0588013000a3d7c0d88e73018a0114816818d1a7d01e66c680390076020475b4067800a2b340028f5f00ee14fc2a8902d008a00146c6819700cd01160a584c3204212b4091804500e7052c0028f5f1b1a04fc09c8ff5004a3ada022c013000a3d7c81881cb0ed21dbc39e88010a7213d479181b3036240547398919015e102c1408084802701140028013159a019e2a881a280b300140ce4045802600140cc804500b2111c0d980ed02da337cb6e917d00fe04a202cc045002600147af90310162151481394e5033101160028f5f2062011402c902700c715140584059808a111c81884c3204211249238e72808b004c0028f5f2062048c0228545204e029c51d8e72808b048c08c80051ebe004c75b81390072111c0c080450986029c8108e7300ee034c87c8239039608ac1e3876f1a3a40ca022ceb7204e00deb768499088640b2009c14501ca00147af90311b1a447c3488013204e4b7c4d986a70daa1b4417184c72042018c06084388027447c0098145088e00148188d8d006e40842248e73036e43e46798337004900de26194ff2fe20f2463940139b1a57c42239031248e39cc2249021098e01ca002c013204e00140228f23006e01640c98eb7011204f406f818101fe1d2c0338e1c80b3001403c4037808a00dc00980590126447c96f87a0812701147919031205a13d400990270a8200dc0b28005024606b45bb90152dbe31241c88ade80cf40c40d580ab1ce5016675b8f23204e40c402c902c808b00140d28078800b00dc2568013204e051c2ac902d00ce3c8c0c28eb7007204f424c8e1d0ab240b429f820d08ba11ac1159551000a39cca8a80c30e6a24cc2d190190822102402283db206640842e083fc80cf))))) (q (q (q (ReplayFast.packedGroup 6 0x302056c033015a01c413c40ad815a018c057403380c603a405b803303c20702019c03302da018c0748711016e1ae436f86c101ea06d40c786cd0d96331c5c8848d27822ed446e80bd0742211205ec4a129760e7c9bd900d201e3acc24c80bc81d31ae436f86c1006603d40da818f00c61b34365832d01d214146638ddf29ea0c1c61f80c320de33640b681da81d31b34019816d0e1606d40c78c7d059e02c2019c6b90d8200cc0d086df01d24f0205eccd9065613fc5908ba3132a2d82019c063016e06d435c86c10d9a1b2c0eb86fd006641b405e4033816e155c019933f091e4f0463e81988067092c36f803307165264956802727820662019c24b05e2320421d818f0dbe0cb40b380270a22553401981dd2c7a41cc66c81db93ee299451995ad1419059e36f8503255a0c14998816683af018c05b86df0d721b04bc785f50be6009c9e0827527121a4a05ec0bd02cf059c0cc40638c7610c436f860100c6123c246856280c75e4431d843100c619e40c740638e1e1b343848c7d03ae076ca5d839f201a3d5c031901083b718ec218867883af0cfc19e849e81cf1acc97395f107424422051c33b01460dec97340a38676039c05181d705ca0ce42d640a383ae0b9419c95170676075c1728cdb06721c0438486a9054a1a4436b82b10ba614f41e381cf285a028a0ebc33b06f622b20e5c2af2d110176157805c81ab1c2c0e584e703a20e6c0eb88e7061a0b5c8c7939d01a9072e0e884e70e164a2c92286ad12ee075467c40d58e16463cbb7971f01aa04e20e4c2a110c62184420871d0bb50466356870b2ef10216042916525da04641238474837f1abc38641b9820a29520dbc37b142d06ce3858177056506c6385816d056506a628b973d10ae204c3ee86050a4e50ac13d86592d39069e34383890d5506965388a35011a288a0c5cb750a4a2dfa0c3d0772f310616c0780b082e3010c5a04107889a112c083954282c716d4317415f8c520d220aec5030725056e823904f0a8a3d920a7d21524190536be2846d03fa0d6a0a4c15900dd051e83b8145ae0a042a0a1c3830712042a09fc34b0e16296a095c16501e604aa016d7051401009e016802701ea015207bc69d01ed031eb6780c6827b0dec002413b886a00ca079c67d055e03cc16d4139a59e005a099c6a70ac904be30c8500825b1c2cc14412b8d6a2e42093c6ad2bbe01b2092c37b0ce60486b1b820c823736b46ea41138c22183c5454111a54e07a2087c3731415031660880c4821b01ac5364107ac3a313cb2740b5816a134a078cbc50a4e2e82077c107171a03c45c5846f01dd041e078956d171503f63858b25083903c60788b8d144e2a8c24996c1169903c607e80f1169a2bf4083954e81fb2d9c51380fd109e0d5cae98b4c81df03bc5c040f181e2218438e938715f903c65138d2f01e1041e42780fda0ee289c0788389154503c630696b522ce1bcc5c4869916e203c45bc85292eca2e045ad8467043503c62658b5b0a5e570c5c040ef81e22d3407e810716f205dc077909f16e22d9c29686990a3613649438548820f14a4513810706fa0ca45b3410781e246fc5a640fd81e22d345ad80fd16f2145c3e3981506d62e2c130820500b24434ae983a281fb03c40818b4c81e3289cb6b821116f103be3428b6681db352478b40e581ca03ae1a1810719f9039e34892df0c8223aa072c49f06820a9c0fe82e8814f029c296932a81bb093c43b40c78c0a10a43078527123a5874bc2844d089615242a6823d018e102c1fa40db8d461c2484040d390aa218c84540cb8fbe1f8483b8855211501fe316807e819331540218c66818b5acc51f40c38cfa062a060c4cd19b239bc80591a3202102f60a9862a816f155c38840afac3e1c42056c14f2c7502ae0558bf10a4a2fa2055c52b0a4e30b2054d7eb1509029e572852515b9028e1d09432812b346c1af4093804e00b435a8120811f0c4c096408d871a0a8c34d894881131a6424290ad109e1bac2ec85dd22b102161fc82ed0999020687e826305fe0c9a03cc079018e380a03cce5d0196371a03bc669125501ce2bb859680db1b7c15d406b8d422c0a034c3850611019e35a8c0c80cb0dbcbd540618cea0d8202fd66d1835017612f81f480b30a44102404d85da5082024c6a51ba5011e03a8c58808b010c53f40398352116c36c403788ee19a4338843d0da50096161898a803f14a4bd840138ff65ef2006c66b0cea133a004c4e711cd0016006902700123adc0098037000a3c0c00493591d6d004e00680050e65003600680131ebe01dc29f80051e06002475b80dd0262072c3b48753105e15442569031205a12d4aba90212032117492040138abe0032008ce6329d90036004800d2d92001478180091d6e03740988f5f1c3a0054256810f0eaa370400f8013202a06bc008401f83923d7a009c42101ae055402980051e06002475b81310026006403a90f3097e18ac0078fad1f16355402e8e728027001478180091d6e3fd431b87af04920192006c0130312004c70e800d095a001478180091d6e0374098902d021e1d546e095151ce6069c0c34013801a12b47af8e1d000a3c0c0048eb701ba04c408787530ed21d643ea87551b820324a8a80a31ce602348188127205a110c80c9571088e115469d9020801b003470e90310312007c81084432032) (ReplayFast.packedGroup 6 0x204c3028373063900e6010826101e205bc0b9836b007214ec13b403980421a8c4cc8039200a5d7402c40f1aba20082070c205004103761918020807300841b581b4806f05dc318402181c204ac1b781c1006e00e401080dd015e2ebc5e691cd106a04145e98b9d1b46215c4278ba1230241f42f5845f17b2042c303828f2b8e129408a40dd81ba03c41da85170dea04144308ba90e3a2e72078c6850a360ca40788bc32b2e2efc303979f26224b2442781150d3241dc5d886f7235e5eb2078c5f92a0903760c083291779008601c803703820384095836f06d6008436280dd0ae606045de86850a6a2e6c0788bcb186e5b6c08a882d169503c6acb91af178e467408a40dd8d8a007c29483b50d0a146c06e9597235e2efc988811481bb1c4406e92df12f20a9419d92db105a0772010c03903820384095836f06d602bc5d78bcd1f12145c342847f003e28fc3c4845f17b2541442b885510261f84078927b17a617b4010811481e31a9c1e684a309ae1a7c059401f803e03c201cc03902560d041a1820c81bb2d24b6d8bc280730dac0958691024207f4be282e928120a3403b855d0dad00de07080c5074a0e9c1d480e1025607a401b800f0e2205340f18f3e806f07a4070812b06d607c40fa81cd03ee00dc06e803883ef04ac07081e283eb04ac07081e903e20e941d481e31ea907c61be8d1b0e06021a0f4c3a507520704070812b03a2148c0f18f4f03d204945a341e98a3204940a741e38676346a0e0c12b06d6148434f81c083bb5b0c6f240fb87365e3a070d56d01f603841b78a3c81f70774070812b06de55b45e58203173e5b5c0828bc317a2149c07d41e18a36145c1da41dd8e160384095836f06d604140ec845d0d3e463c0dd846f173e2f445dc8bc30a6203841b780fb9b462eb2070c12b06de041469e836f02561814316836b020a03ec085828f2d4a20dc41a87cd0e3a4facb9e851303c2077422e8203277615cc070957b195e453a0f0c105001e5f14956870b03d61114baf8bc683bb18b497f938b041a0a340ec870b1022240400586d881f70dbc30281dd10ae204c07d41dd82560dbcb9e8513020a2ea40ee83b5173a06040ec870b231e002c86c8a3083bb5b5c518412b86de0dcc1b5812b28e60774586852319221c2c181841c83bb04aca3981e31a0618141b7837303ba2c141018a068257078c681860506de0dcc09581e1161a117458285351b3a21220f0c14306de078c681860d06e6078409541e386de0dcc095956d28e611bcb80810b0286186c0f0d3a51091051e0a3884e83bb0dbc1b9812b1b2e21220ccc1a3196e06620edcba1003e2e6a044c5330111075e1b7861b033e143c427864b0dd1075628c92e283a70dbc3d6864d057a1ed43fe899e834323bc43083712352469484e419f84b20e3c30d91aa833b1fe438e8218831f28ac52c8a651bc63e7a0bacbc305422cda06cc0d9275104e609c971e82cf0e54b10415d8e160356b6f84e701a9054e33484770da2258425092bb07e20754291819c81ab1c2c06a8acc8257063c5854111972a4b6c05181f7037503d635f835281831b5c00b86d0815f02bc59c83b506f6044407a870f189203045e2836f2666213c863812b16fe02bc59c833901ea19cc24f412b81822f141b782f31a8104460608bc506de02bc09e8b3881eb03045e2836f015e2ce41da981b027903a61bb80e4818344b405796a3167102be15c8205015d02f61979337077207ac14584d4815f2f140578c55270e213c8639648815f59248d8885b08de312488283b4815b0a7cb4c408781461c42036c229016101567e683b11fed00ce0558c4719f630ca004c1d3001100a606f8dfb2cf1009e4cc82a7011657da00bc0550066009c290968d06f607040fb95d7033e05b487a80172f1d009e014805500661ae4366837b004e577c03682b0804f00cc01486b90d821b7c0ae802706f6021c1708b5904f1021e36f848d0ac602ba031c39b29c100a601980870a46329caef81c106f600a4031408780661c3c041c34119490156218803300aa020c1a1834127a214340fb8d62810700cc018802903260654031c1f709050156b6b81c10ab624ec0c4954d00a900ceb6b86df010e331c0198063055e5c2c0ba81c10a0e0b22031c6c10d721b7c2ba8087198e0a74019806306d61b3436584a1015a52ec1cf8083017a0304289805f01d2213c97140e9a0ee431cbb38a3f22e2286a05eca31143e282c4ca8a5a8107020c36f959129ea03d494e40ad8d821ae40318083006612844b086df0d961c2c38495dd07b65644136852102be32ac08040878a42070404381f90179021e05680870d82123436595912bb9030606080e9206e126475c40e98936125c75e40c1931e410a056c521015902be04e80b6815b1234031848f0ac6121c33e86cb038202b4057821f07e64dbc05ed5dd174e2442057c6df176a1ae419583a10dfa10c430040ad8c5654240f4406386f200ca02fc10b140627bc4ca89ec80671b2c01980630e1614840578153015a02f40b6834d210e017c286850b0cfa5b342ff8399022102f6b4d84a0815f1484031870b036a063c36682cf114602c2056d1b704f1020e36f848d1dc5018e36086b90dbe15d403180b70342018c05b8711036a063c36f86c10d9a05b405684a102562ed4041816d08c610541d080c524ce)) (q (ReplayFast.packedGroup 6 0x36441be870b00421a1428f81bb17825c5401880cb25162994540840308fa1a741f190d3203a0a840db402d82420084542806b25c62994427869920ee00b2090c51914de5a0428c8a6f2b86299451e8121142e259c1508a851b22510cc02837d02b2189498086231501048628c8a6f2b861b7c34881851b221c2c0dd86a3286e26241cd8121067613bc111820c830b28f43428a8519360494515403383ea2bac1008185179607dc3428209042602c410183990066048c1c08ca927f22cf2109caeb17960b445c24209988e080405881f704062fdc90887fd00424b92100c185179607dc63081d715d506160818c47004208046308711000a0ddc59e85e1030a2e12100c1f70206311c01092e310aa08040b38b8508fe02c41de8b3d257e4a8462e4201872e02c20c6c021031907f63128875061658320fbc519188e07d6b6b80b083e336ac22241e99ade57fc60141e3840a2e7a0eec4431a2d01b6838806c81a304e4068971e83970ebc1d39298836b495482041a5892627e20cbc021027905fe95095110d5a5b9a0bbc56304e9029605780b908fe02940b8872b171a2bcc6848c6482d335cc076415582d22a1202ac0552021035e058851b14b5006600a803f0842035c0aa80530496006413c417380d629720a3c0210009018e351806281a70084ba040cb828e02c40658a412a0a215c40986052d4a27ca065ca4d019601acab68a4e819729345218a4108fa051c05884d92ada293c34c817f032e146c06987e909720f740659727079a339446f8a49061e292a026ca2f009a293c4f984932ada2932026ca2f070600840a380b1148201349998a4302fe213c34c94b2828f051c50e8323145e05cc5278197193505ce0a38323073636420a3c14702ee293c5fa846f028e05dc5278021149a01ac0b941978d0a29020bbc3951b21051e2378a4d0c0a28bc0a38a4f1b220df44f996412b82169c5248a09106a137447d4147945e0e0c0a38a4508de293401095c302e7290c34c84e51481051e51786ef028e282419d837b03ba01ac073414792ce290c035c04d00d6570c0a38177032e287c1c38a412eca05cc0dc4197809a01acae1814702ee0084377851903aa1c1c4278a1d230241dc64e83870bc21a6c3798a2f1412178c96995fc82ef008451183b50d0a56841918a3482e711bc430871d00421bbc52c8ff92d46282a0a3c45d009901ae026802100d605dc175814714ae14640ea884f20ee065c1c481d702e604520cbc177028e07a20bbc06b0042065c0bb8a4b1506295a0bbc06b009a139c23781a502ee29342df8d152d620cb450495ab13e5069619181b88277162c09d4147809a01ac0108697034a06d4518814703a906d60da80210396459c430871d08be32e20e5c37d2c41065e010806b036a1c1c34b8a4103aa213c83b8196836b013403581a50a320c8c51841a58b1a0d1c22e81dc82ef01ac0268177034a29540e581e2834b05dc1c18021190a06d20bbc177034a28ba0dac04d036a0bac0bb81f114ad06d60358a41034a14640da41f180d614640eb802103aa213c83b838322ce07a602682eb13fd078e52482eb14f506e601085350e0e146451883830e4606844278a0b0f6e06e20eec02103ba14d438385191462295c1c181a1190a06e450541dd945e290452581cb8d2e19920d2c3230099065eb8286f113e505de035804d00420bac0bb8a3914aa231c0ea884f20ee5c144fe4177809a0bac01087b7109e41dc0bb81151822459a0bbc04d05d600843db884f20ee0ab40cb8173918e01348b3914108de2a02035c06b2b860132035c04d076a1a144fc846f0c360084537828f017d013637780b1009a05cc0fd808d109e41dc0bb81a5038201ac46397b883835ea44fc41a5816201340b981fb02ee0ab4294816f032f0df497a4177816205cc0fd808d109e41dc8c08177136e202cbd497c913e905de058817303f6013401086ef02ee1c440c6c379000905de046884f20ee06348d78176831b023442790770a52466c40591af145105de53689c9144505ce9f7804c811b008499987b714aa4acc65c9597141501360588021009a218484c871d031a4ccc518838304224bbc1da8159090e2e546ac808d143d01360588021009a07ec0bb81730dde52ec37a81a482e702c4377806b02e501360588c110042459cbad81972666146c42790c7009a06d651781d713e50136243909f009a056408a857b260228a45ca8a14832f295c2658a40831b008438e93331462282c1c188ee82ef05dc01083b50aaa29b48b4933282ef0084294819d04222184bfd41738dde03140b78a3503ae27e20b7c021033a154a0a6ca650a4a29ba095c0cf11cd0486010956d01aa29949458a810d3a15a48588a4d14024b0c1be81210b5e164c40c8323213238e451e92df0662285a090c0d514ca1a8c3688a590d2211f450b8d53064628f2087d07d13e903c61bb800481c3216c434909c81bb1ffc42d821881070564289927680731a44182830b0b290086010820500420dac06e803901c21c4404180eb0dc24614354833b25ee4b6c96f8979032e10940e584f1053605cc2a5408381060082070c0e101d20082041c2a700724ada02cc29904e900e61b5802100720394102403986d6008401c80e104c257440c68275010633f201cc0212d820374058803906e6285c087950510ae) (q (ReplayFast.packedGroup 6 0x95400040db81b60002140c62d30350146028800083bf077c000427f88de0002001c003000109f6669800084f718b46e64277992e0002138cc79000109b631e800084d3127c000426185aa0002129d597000109461ae8000813b0274000424f88f20002125c62d263909262e3800080f701ec0004247b02e0002122c3c7000108fe46f80008477192400042399b6a000211bc301000108ce3168caa84631624000422faada0002116c9c7000108a6316938a844f4c9c0004223a35e000210fcce50001086ea808000806b00d400040a1814200020f9c1f3000108668c98000842f18b48e042158b7a0002109c5cd0001083e2e18000841b1c2400042098c820002101c63f0001080631d800083fb18e400041f98c4200020fbc61f000107d62ea800083d3191c00041e788e600020f1c45f0001072614b8000836f11b400041b39b2206cc1cd41b195e6010c572402d8a5200b20c7cad703025be456f4185838a42ba0b7c16f00d6059c501416f82ce280c0b3816f02eb280c29989f682df27e44fb852d0a6e02c4bf280ca82d71814293885082cf0c8c107938b2305057e28c818082ab34040c041538d0e07220a6c53f130904ce3859198817f008405f412d80424892090c1fd2371030e33880c281ef008464240eb86ee03aa079c6dd02bd039e07981e681ab008464440ab8e164472032c36d0a29013635385f0805b145c0b74001800200b45f0845d00c900b601680ab00ca0084000800506f60de45948bad009a16e4604404d8d0e013400089672efe30a4b6e8b68815702ac1918064815701940008a5900022eb4096804d01560e0cbb240ab809a14d40008861070609c447781592bde2ca2032c02d00ca00040c08021000201341018be115a2149cb608bad01ba46c43d68b69073202ac1c09010815700041bd94df16510196016804d00020604614852900ca2eb4c078b6900420674430917115a10196108804d805a5b5c00083b4805b000452c401782da04ca000c0ab005a146c34280010042280415e8a2b011a213c86394df142e019400b83472302275c32e8b9514de0ecc026867f0193122424586dd0ac6057a00bc065015600b428d808d109e431c42a87e90fc2008400083470d0a29940c78ce1261e03e400b8a010153275ca6f8657044d005e3578a650dba00841a3814d0a5601345008629086e4204b3194df002e056450b82ab196a2542032c0ab005a146c046884f218e41dc000853f150a01ac054806481570004016851b2dae02ac0648c5503ae2b8a064c02d0156000428d868500421ba442790c70a7e1c44010800504222be4a6f815281575b5c06a8ae301aa00840169333109e431c42a87e90fc2032417982032dae00041a3851b0d0a275ca6f865702ea31d461680ab0ba10356010802d2666213c863918110aa1fa43f080c907320bcc10180010a361a1423f83b3158e275ca6f8657163a343c3818be88193080cb6b802d0a360084999884f2302032406a8b7c819300840169333109e431c8c082032dae00041a3851b0d0a0af4016851b18ee5adc5634001804241c4064802d0a361a140008a3d1786080c3748b9f2eda213a000c0c92d820002036c47d0e590006064806d02b200b428d868514de32e423f8855109e46041d980cb02ce0de400093cf01ce574450b40e794564c143968a812e0e2992064c02d0a3614fc34287110dd20014427907720e20de406440d588fe0ecc5ae40c9805a2f0c5ec852902165ea45ec406da0e20324016851b0a7e035451e8cb9109e4604b23806d041e055206ac0c908fe00b428d86850b221ba442791812c8e0ecc2948b9f04062f62064ca6f0b222f0a018c5d92591004e21880310a3e11c4aec81f9122e004c13940338676039a016c033005a0354064812101ee591401086850dce213c0b5980f030a17a45cf819f158d0616c0780211786067c571416b80421a14373884f20ee0614c07816b1772067c56d418580421b9c427980f05d6050c9128115033e2bd20b5d6f90d32179a07bc03308ba00cc01696450c0e00cc0908021005a0354064868501ee05ac6268323020a173c5e18b3702ea19544b390cf185a1a5c2738c5108e201d468a416b8c0e17642ef81d51506213c5fd91ab020a078a07bc02107060e245638a8301ed0486291802d01aa0484b228c5482431174279812082a70dec5a24121805a03541a585b9015e14640f490688193591409085190192054c0b5834b17b233842dc8c4082d7008428c86850e0e5be464d81d5173e2ee442780850bdd054e28c8b511726075c55340c98042048428c80c917261c1cb7c81d516ba2dcc427808520ee190c8b38b8e81930084090851901922be40ea87072df20e1c34d884f158e2b6c83b8085124d03260b58121070a008428c95d106f2498414e8671030a0d2c0648b4502a607fc197852309de0d147f941858d363302090c68518aa2df464d80f786462f0a06ac02d0e160c8cb6e8203251606c407b851915c631445e18b7d17e2185406a8c2c81ef06c4385841d09ae4a2c10196dd0d0a16ec090818519c22f0c5cf80f7022906165ae8b8f01ee2df2090c02116e62ee415e8ada805b00b4385812101aa2992090c121005a06145378323147a36441be870b004212b40c7849501962804bc289310ffe29f48d8810525d6285a0c2c323147a) (ReplayFast.packedGroup 6 0x17e025805f0042012c38580b1003600e40ce883510121f6c28b887b10fe27b4959884f230201cc06580c7041901ce025870b0162145c010801b007203748d892b3109e460435794e106fa25b42f5810e80731c2c05885170d5e008429380cb29c20df401c805f13da4acc42790c712da095c079405f8926083201cc6af0e1602c429380cb29c2149410e85170dba00841bd867f00be09641438617092613dc11880030cb6298401c82a90135017e29380cb0a4a03244fb404b8096006c010800506f61abc02f89ed0926086202fc0130096006c3578021000a0dec02f88b106fa02ac34382a1015a27dc242821900165d0442b8855109e481c89b90c713fe0d3c090825713fa01cc06c8272815b32a4ae085170c0a0aba055ca0f13f25704303860514d607e4127405f804200141bd804b00264b0c1be805f00960084961837d02ba02c492280cb07ae149c06e91b1069e275c4fa85df1b39017e0ae8a0f13f22d94654404b8026012c02f80ab04fe1834287869902e6017c055804b004209fc1c1856f03ae01ac0ba40ab80be012c009827f004200141bd80ab0522283a055c3830042181417786870542068493c84f513f1017e0098a7102320084002837b0042017a025c01b0026065c0418a19054200840588a710a2e012a041c0b100420e0c1088a0f0d0e0a840d0944f0d2e043202fca190542012e959884f218e0dd2009c01300964e1c42790c729be017c501896700db01ac4fb405f80361abc009804b270e213c863860505421a1c15c86df0042017c93c896d02b2095ca21852101e64a7403f82170cce018e2e5819a80bf4e1c42790c729be215c409860506fa5384065961d06fa364405885212b364edc4fb81cb13e9012e009801b0096017c1be821a80bf06fc05881f905421a1c218852104aa0404037825702b20d5493b8607180d012e00982a10d0e0d1c13f81e32b46031405880cb02b200cc06b927680670e0c29781a08027006c00980330096017c50c80b10042078cad189ed0196056429790b280bf00840fc823701b627b450980cb04b218743db865b109e109c86385210292598a025cb95014500ce13f80138036012c02f80130066218438e85a70556034a009c5130dbe018c0dd80ab01ce004a031c06d10c21c741ab8a0a80bf012c058851b092627d2025c01b0042322442790c70106018c2f2861113da017c1be8d990095020e0108c89109e41dc40b803313d901b6302834700422864a5a91410c96195c34c92792c962832019c01b068e00845ca837b00be00141be870b027e00cc8a0916708b1018e0108c8910ae204c30296a50042322442790c710ae204c3028063009619443418685069e27b412b837b280e2952031c01b06fa27b402fc6df172a0dec19c88d68097012c4f680b10042322442a87e100360dec97b80f9261e27d2025c01b13da2e544fb40318042431c8d0825b04ba17942ef908f106a1ef43cd82a306fe0cbc857817b015a4cdc10583b9019a037c11a81610ec61d9c3b2874b0eee1e4c07f81ef052a01b40b1934d232e012c17e401b804200c4142805f057a006c4f68031050a0dfc84787bd00be0084374884f218e468412b88550f2e10ba02fc3470736017c00d8d910162146c505805f0a260a14018908f0f7a0a8c1bf8021065e42bc0e2821b0c0a35f493c80f902b2066a02fc28500620084ad0805f14ce434423e8a5a80bf00c41bf82850042568400d83470546018c065808314e2046415e805e8233146452d4083a13e020c850406380620dfc14280212b420a8c03195c301ae49dc0ac93ec80c7111c018837f050a423c3de80212b42006c50c90af038a29c4031822114b5018e58184e7027e2b32018c01b140a00c4516896700d62882018c01b140a00c49c3884f218e537c4f74031868e083471c401b850a0d1c01082b90d22018c50f80310dba07643748855109e1f843f491810366288c08c8a212f0a032c314801b0162469c9878d0f038a03e41bd8695033104660318a1f0366288c23f8021050a00c40ec86e9109e46041a3811901620ecc065839b2a2106ce010828500c600c40ec86e9109e431c34881b3144225f414e89d713dd06ce0d980b100420a14031803103b21ba442a87e1143e0ac67889726836706cc01841d9943e146c05881d9300900c60318a1f050a0d1c01094bb145a01ac51086992dea00c4157c27f016100c634c851b0a5a00c48d94063850a0084ad08063056229c452d8519055d0ac6031828500420d1c15886e9109e431c8d082570bca0dec1cd821b004209d4145826a856300840fd870b0279018e14280212b420dec002813f01620ac4031851b020a301cae689f480c700841bd8005211e20d4151837f0d220d1c93b81590b661a8c106800b018216bc48e806301950ac614280212b420dec002813f01ae0abe15e8a02854f1a1467a4285850a0a9c328864b00420d1ca5d959f05de0aae34289f4850b1a1434386830042287c52a8a0b046e350c52b828513e90a9e3428a5a853f01ac09f429988ba032a14bc1e301950a4628c8a0a83e30df4b84416f8c5a05ba0b3c62d02cd036631680d8827318b40f840d18c5a0342013c62d02710006013800081d303a4000405980b20002088c111000106fe0df80008147028c00042838b520002072c0e5000102de31680b684ab)))) (q (q (ReplayFast.packedGroup 6 0x1462668419048a05fc94d4041803600040e180cf00a24124783806b095a010429f805f0d4e073403090452c2604ac6a8848b25363afc0848245261209a2030c53f003200fc26d8ff720220ec48278fcd25360722020c06b02ca006c00084ad00a23ca478390490386033c02080191fee04d439c875b0f52019c030803f09b615cc808822b07620db4b8083351f9a0aa4339911319b90106000801b03a20104035c0510002006c0e8806b002a06048c5819100424042035c01b002a00040288f071e52038c824904500d640fc28d806880d7070ca98845500560d92034c13729b6102425992fc80a3000400d81d100a1019e00d81d10001010600d80010386017c095929b099a033c0e681e308260102030c6a7003600040e180cf04ca018401f826702f202d405d40618cc24c5c0458368808301040004051803600040e180cf00a2017c03080668083087c020836480cf00040e1801b019e07340f18269017607fc0204061a536239c00c84db10f24eec412405f819e5c24a88805e80a30004028801b0386033c112978f00bf08cc0fc40518002070c02891571362017c03384f500c23caa033c9b115aa30ac84481e309260532030c24b03c5017e02f8ed509ea02bc0108efb21120dec362896717fd017e4d88455096a12dc79284f5015e14b47d480210c36402c379908906f6218436288ef17fd014600d8f0500a2017c25884b5208640f420b901680bf017c61a8ad703ae4224362405f814e0084807908906f605346548bfe80a33c9c279843b2cda014425884b5208653fc81e40518042403c0c88e1f1d7a0244673404b81321144ab84045aba6000201cc591000100de5ff80ec803706f40004013816e0012005cb9909262b02001c21511f500060058013000200e400180511465000e001801b006d00e6001801b0026040c51f40018006006c009806b147e0004b8d8a2c8003006c0358a030042002c13f80b114b64ccc42d87bf10aa1e5c0008a19002628fc15383850179000e00d8001054e002c13f80b1002600840c1808d10aa1f843cb8045147e286452d80af00721b8410f807b079a07acb93933714ce28b435382ad00050116005827f0162060c046884f20ee006c00082a700d629d4bd489f7211a070201cc01b00020114057401b845e002e00d800b02ce296c1408021000a0de4005401b8042006c01c838900961a1c64a869900d9012e01c8389000227b201cc01b000200841538aee80370004035801b009600e434c8a0c809718140108687270e5bd442b86991026012a01cc60d0c0a0004010801b23da1a14505401b80160e240b7400b8002004c503938710ae204c30296a50026042a000c0130036017c0308a3f00d219fc19d800101621c2c59295628003006c0098021000220d438e80388003004c00d80690676018451f86dd00be18143488001147201cc147960f2c3a16bc06596b126de0b7400583f300cd01ce009801b02150006009801b021600843db806900be1814b0795c70b5e0004b5840698042004c00d806914721edc42b881300be1814039960f021501ce0108013003601a451c87b710b21c7c427918110ae204c3ee8061147e1a8c02f888b111e1a442d785b1022a1894ac3960b00e602c400080c1261228d4bb08517018e03cc06540018d22017c009801b00c228fc08a86252b0e582c03980b110b21c7c427918110ae204c3ee888b111e000400581272ea207ec0638a3480e71c2c592945480d3004c00d8a1b2c7e004c00d80691a860452034c0130036017c034810a80c3004c00d806b14661a64377805f004228c434280c52de9017e009801b045e28fc028806b14650146028884f20ee004c34c814480a309fc0588013004200e69998a30803700e40108377000a04fc14f80e900361b84075808f00a20ed452e86850d325bd41be93f91a2501460108377000a03a401c813f053e01443db81d50fc62952028c60d0c0a215c427881320ee48b4025d6a513ed00e601080e902ce4a6c078401b8b560006028968d0042012c05880510072006c289869106ee0014046806b14b602dc353829b109e02bc23f81590002460458184fa80a300e402f801300a2018408a862501f50186028851300260084085839b0c2e5e3c0fc828f04d5017e01c804b00a202c428980130cfe2e5423d8a35011a213c8c083b30192032a028c01300d628fa025c03900420a7c09e40398a46148401c85130572004c01080b1009628cc51a819d1012008c0468a3110aa213c34287e123024c3ca3c919f005310ac014404b86ee001400d80b701c900e600985210a4602c453a97cf0037059c02840138026006c0258347027e06e414c4013803600e40258013004202bc1c1829f076a297434286992dea09fa00dc0390096004c00d929b00c2017c057406180c2078c58140618162084428b808d14b6213c23f918123e20a5a001c517011a296c427847f23020ecc065800300c2011413685d680c3000c41d809b04be08b202fc08300d6021a01cc01300720694106804a8073012c38580b100361abc17980210072017c33f847b00e6018406594110c0e181411889fc80c311ec15c802101ba46c40ce87e70a2e18a4a70837d214e215442787e1230213e42f5842700c20d3c4fa89f70ca21202039c70b0162008406e91b113ae0f5c065849303c5) (q (ReplayFast.packedGroup 6 0x34f2012c6050d0e1a14583864d1519007634280630769001e0318007007600740058021004a00140318007015e1814ba08857109e448483b9439009e4504577812d06f21a6402e804b22ca20b41038a9f00fa3432025c6c5118a2b5200ec0630016001c00e80ae804b018c0058007015e009400ecac1009e0a3c00e402580c6002c00380af0076013c0108605004a04b4025980f010a017657082ef0229013e2c8814280970084ba088571026183430291ed0d325a9456a402580425d044279077287230bc54f96f7004a1a64042845680771a141da4025804218148e1812d16f500461c18350800f1644003800b002254bc003800b0022124c22e8ba08023050c306800703a20084302845d00220a2c147801b2246095c13a827306f607ac54586871ff20a8493e885502b21e5cbea80268023050c008801d8c1a1814b5280bf1066192ca0040118c1a0084302801b017e0ccc319400780160084302929b000a001c00885170dd6215c409801b00e60a3cab2837b001e16bc137801d028600b200ec04326de2f4a008c0070016004400dc5910215004601080050c0a0dec1bc8b0d17362f34b7186871a56069c0968b4b10e620b408a40078016008430283470022006c00396e3003a00941779744804b2a445768687132a04b4550882d15d100760af881715ae012c5764007803600441a3800b0042181428b82110dd6213c863801d126e275c0038aa90076013c56e40078042002c94d8005000e008430286eb109e431c1a3893713ae216c3df8aa90076346c0c28068803b084428b800b25361e24010800500c6181401286b50246001c01d8661099a02cc049801d07de01740d8835b0276110c23440258042181428b86eb109e431c8c088550422002c94d800500c600ec00e802515ba029c57b919f0bd625b40d88ad303966044137800e8077205c54a40258d0e0a8400e97df15b9006e00580828023002c010800506f6002c0088b1b04222c7a008c00b00423fe4150884f218e275c56482111585002e0108167057e022c005801101fa2c6c5cd8ff90542213c86389d715850046005808b02ce018c01080110036213c863806f16662ef415089d715bd006e9c380fd16650046005808b0022034c07e89dc802303f4045800b10ae204c008885b0f7e213c863918110aa1e5c15f81670042181401d8065004a41b41cc8123030217cc28c963502b2006c0e18139032a034201dc00b02ce181401d8bb30c9a2b5a01dc00b0c0a0552012caa10c9a2d2a008cbcf00de2a42005c08b00c60084302800b0c1e023c42b8855109e1f74409879723025874b528293004a145c29396cf076605ac21484fd0cba071c1db844d020e004401d82c511650096031808b0112023c005853f1bb20234012408f83c20352046c6ad02ce0084302885710aa213c42d88130f2e431c3df961d2d4a0a2c5478065011e2a7a012c0250116059c0318605165a2ec4b348ad4804b002c031802480170244046808b02ce0afc03186050016025c04c8525273e41b458b8b9711522d5204cc0210c0a145c375884f230202642f1826a8133145c8cf907d17b5025e01082bf00c6059c0058517011a18241354091811a022c0b382bf00c6002c28b80210c0a1bac42b8813057e059c13596a50bca1824089810b03e23692046c08b02ce022429f8dd9057e0084302828b051e0234356810b15164fdc42a884f10b61e5c86387bf00ca2a64047d06d0732370c09180c30bea189419583f304e502360458167057e018c14780210016042c55f8a8b273e121434382a101ba2af46c191b1039626fa044c16700c6008430281e10dd6215c40980888117059c031837b028e1c2c04581e1020a15cc0c08519188659046f6408b80421814375885710260dec0b38089ad4a042c0108063057e051c38586050dd6215c40996a510b21c7c42790c723021f7411482752e3e095c8d0906d153e2a6455088bd1172031a041c02100ff0dec0024063abba106c21885210dbe05b4b2297912fce199c3378911027201fc082806280cb1a1c695810b2c860192039c1670a7e4a6c0c6406f81fa08ba036c4410c0101ae1ce8d1b001101a668d839d02b5019e2fe826304be19da030c33b0d2223ac19d82a501460aa41388da680a310c4037404b80420222002d29b0009010638e819d26660ed2013c5230335009663d83b48027012cab880970139003600080410a42006c0e180cf001201040c9800d13623654009903f04f6009a009c00913623c1c79480e3003601040c9904503ba01a2006c1c3008211540f1929b1e123b040da904726b2126c221903a8013010400d80010386033c004819503260144009800d099a009494d81e3004f1dec4d280a0804b4a843bd4013803600040e18041032a033c0099709004e08ba009c01b0002070c06784db0032004c0208009032a064c02884ad253600848088f211d663bec70c81312ed602449a6802509e60c8412081e305ee027a028c0cf095a239c00c8061000900262ad800880270004028803f0386004cb8480d1045d004e020801b00a213a41ad8193007e0064256802120223c847598efb1c32004c098976b012200949a683210482149c29482f703c62d7a030cf091ff649fc76040518cc2133429f80410036065400081c3039a073c0958051176e105402fc90100a5) (ReplayFast.packedGroup 6 0x79c22181b700ea558c36c801103ea083c9d182450796045c040401d803a2322034c01d00d101ae00e806a801b007400640a7803a06c2043c01d010d029600e80ae814700740c540a1803a05c204fc01d029d007e00e801e813b007405c4043803a010a04dc01d28e5026600e81ec812f00740f24095803a346a049c01d126d024600e89b0811f00747c4408d803a2f9a045c01d16d5022600e8bba810b00745f54083803a2b7203fc01d166101f600e8b5e80ef00745644073803a2e82038c01d16e901be00e8b3880db007458f4065803a2c52031c01d17a5016e00e8c3a80af00745954051803a308a027c01d175d00fe00e8be2806f00746054019803a309a007c01d15a5002600e8019006e00e44d8800f001100de00284e9007e13ac128971f04f208ec126826880335b5c000400f80025b5c007800503cd003e0058001000a003c274803f09d6136c03a824500ee369c1218e46801f00d4002842100ea110c2d693af043e052c0a8801d1362401c00e8005014626c4179800b1ef200dc1db8be5001e09bc0be400b800a00040e681cf048a00d400586d9000a06540db826900e223fa005c01d009e001400081cd039e091401a81890326065400184210032002c1ad8ccf06c65b5c22193af043e44f468d806b023e06ac02d823f014a094401080550a5e274a027c005000207340e78245006a06540288039003a0e7400081ad000a07340e782450d5209a419e824300ee0c9a024c0570cc209dc36d403580020074b6b8049006a013c0e68157029613ac4d88039215200741ce977c809f0014024842104c20f040278051848e09d2027c005009210841284035800a012421081e700ea00d41468077009e13c48fa8da6809f007400286a9006a080c12780490842079c03a828d00ee25e417996d7029605442758327136244540b44035803a00140248421009e079c03a96d7006a014442389b12151014600280490842013c0f380750782391a027c005009210840e681cf0016006480b835b04c2369c09191f510f24e6c11d4049800611a400281cd04c21b64024828328b609a2024c005036e01c201dc01d0739002600e809480070014004803b0006000402481f702da012e2908050809300740108c5f0092045417781d70c0e144c62b959b020a30c44b38b3a8093007462f83890c36008402486f310c621a43cb87bf2a16603c59d8b8313ba02f2024c01d18be1a6c4638b8280070074002800900762ba401c96e3021601245488aed06f6000c0888ae71b0e2a82024c01d15da26540d0896715422b5c41684872f22512201dc001003a00ec5768697000a164400d96e30caa03dc8b38ae702a6094c548403b80125b840248009000a00ec00040498002007400480050b225b8c024804b179a30d459f82a129be1ec415a818080971a5c30b86f310c616442b489dd025a1774bc8847b1082012c1508bb328262e6a025cb2f28262c6a024c5910042012407b81810d0a013cad0804a809f094c5e34049803a16445e68c3517f218540518b868013007402783472dc601240028001003a018c6248181003a01b4050806517f22bb412c80210d4e1464498879918b60564347823902460024654831506165b0c59f406d803a01945fc8aed00421a9c62f81810d0a146449882d118b62e1c10f807b0426048c1ec911707e65b9c01f84430599019600e8aed04460604342851905a22e1c091801d15da1a1428c82d1170e32a459f833b054a4fe46df837b07e61a32031c06300da184c03296f080db018c56f818100422a0c5fe8ac30d2e01961118ae880c7008446281d7033e181c37185130f2a060428c89ad18862ccc03d82130d1e07fc2e782a103d60d6c6bb82cb065a03e469c81a2809f007402480050002006c01c8bcd2dc62ef430d80210302007458881d51506076c4278223030d01260028049009e00e41f3404f803a0014024834700425b8c00e818f009e078c4d8857d0342218459991cd0301013e30d88c504b2181c862804b84a6028c0774049830200746248519186a00e45e68ce1170e028c59f8aed2dc632a201dc16d03bd009e00281e2804b013c000401d800a08ba008c06d04fa07f436c400b839e00641228076800b001400040078d1e2eda002c02100c6001c00e9741109e41dc00295d30022002c1da81432ec9002e0038021003a5d044279077002250e400295d30016018c30285e9004e04940128d0d1a8603bcb6387e4804f0084002800b00fd0046002800b00220a040cb401180c6002c01380ae800b00440058063015e0014013c00715a618143268591175d0016031800b002202bc010801d2e82213c8c0800705021464b1a8159000a181428c847f0042074456684d71c8203e4013400580421814002837900762b4c6cb8aec8077181432681a917990046010801d2e82213c83b88571026001c03186052872004402797652d4a2a7a008c0212e82213c863907710ae204c30784470c0a013c8f68aef025a5d6cbb286570d2a00ec1a388c50022017456f8d6d02b2074429184e71062048c33386750cfa560c0cd8575009100ee30296a5003500960109741109e41dca1c8025022a1c8c5bd402580425d0442790770c0a466c0968535029d00762c8800700421814327801d28221a14012837b0302051c34180212bde04140ac8133025e))) (q (ReplayFast.packedGroup 5 0x1e24230804c80330024011800c801f00340048019006e003c011c00120ea05b407a400f8046015c01c804f0042000c0f092b3109e431c0074023803200dc01a800c801f537c0074019800200640b68009003b0014100804a8033001400c8021000602940f092b3109e4604bc281e3007d0066256800d0012021c02b400d8002001402e80210006006428d8685266621543f087e9003a01c426c847d261e5c9c1e6821f01de008c15c967b001a5b5c051400d800a12f425d800d0131008e0218f110149007600c805d003a1644002802100064ccc42a87970fc2213c342851b0126008c670847d2e4e01945b683cd043e018a011c005218e0084001807f01124cdc1bf865324ee537c0f5803100f6010c02d401d8042000c00c86850a36017400e804501120af4041401d8006146c67080450006146c010933310aa1f843429727079a4c3c15c88590e3e213c8c095dd00060294047919f28f6008c0144019800a0174001808b006e0074028851303c25cc42d58047007e013c11f800f0c2a0062028c00500be1a0c129805080bf022c0108045009e0af4007401d800a008400e805700be4cdc0f5807b0139017e00e80210f2a1e5c86388550dce177c10291a1009d0176013803900065b840f080a50042017429380610116017c02740618f1e000a02fc1d30442003a02ec021007e01f40398685057a01da004c02700110166002837b00ce0162016c02500590156002820880930084625860700b9011ebf3894b2f2100d6000802f800a0a9419d827f1b4e019c1bd80591ed2136c030402b97de3dd200ac0a100dd00361ee823e801707440058005035e078c0e681cf048a06b41be8039032606542898003038a09a40db8443001a005426b854f1012201c3fc90990e3a41dc01d92f7049200ac00880a501362f52015c5130006007c01090a6802b1a9c00296132dce4fec113803a801b08ac004800503d2091400181c5012200542a6880720ee00348178eb5204a3c0403c8b5319310036002824506fa017cb50910101360044124803a801700140f181cd039e003401c8189032a0744015802f00d602543b9800504d206dc005805f00a9002e04b80210016046a017c1d1001200140f4402b83a200240028189039a048c0e18269067a0c94009400d807206240ca800503a2073c0e681e304d200540db8443001202440fa81e900560034023833d023a4fec2c08176801b025400681291b2a24fc02a402b88020fec124802b005e4de44a140118dee4ba42b8400b848209e2004c003001600240088001000a0124091859100d1004601c800300160024000803500d2001435481f30882) (q (ReplayFast.packedGroup 4 0xb4001400b800a00040068027012200e40f381b70016003c26b84f102965bcc1be8007000607845f68548801f00e40038143000a004401c8027000206dc005800903d200340488055001e36548268fcd208a3d8c2218013082208f40a08b272072388473b803d1db65452008c005036e079c000800d004e024401c800900aa001c1be803b0d5201d436b86810022144c01086e901c2213c8d8907725d246a400d4011800a0024013800d036e079c01c803b00ea000400581e90122000c14481e10055002e002800d0122001c00181c500160d6c0a1800f0076092400888670e3e07842a6400f801a024400181e120910036004800102da0072003c009001a001c04380150042000c007933310aa1f84342851b056200340078007002a01fc00c971b0111006601080032666213c86394df01050056006800f000e029401c8027004201840019333109e431c42a87e90fc21a1428d82f3010a01cc046930f015201da003c001000a00e400a8019014a0024006800f0006146c3428021266621543f0805508fe00a40218061109e431c3cb802f043e01ec1e681eb0946135c003832d058e009c039402fb01e018ca6f80a680531a4419d96b11a72135cb3392e6802b00840078019014a01840048055001a0004017801500da1a3c0ff93c70047) (ReplayFast.packedGroup 3 0x2827f0072009c00080110016003400b8009000e000c0f0800f076a0084999884f20ee5d6c15b40118016003400b8009000e000c016809e80130034348800b00120cec02a88eb1a7213ac27480590ce6014a006c00b2dc20034010800700060e0c108801100262c64297975b00822182009c005000e000c108800b04462cd434b861323660ed2008c005000e000c00682110706000400588ef006621848b38011044601240ff826d0045004610881e103ae2b02006c00700060084006802d004e007c5cc86190022218401286f680230104001400f800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38205 : (runProg 6 (evenMask 217) (s38205,get4 s38205 0) p38205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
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
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h62 h64 h78 h86 h87 h96 h102 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s38205 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,Z7728,(R u1 Z4 1)⟩,⟨Z905,(R (R Z4933 u15 15) u87 87),Z905,Z905⟩,⟨Z1816,Z5746,Z1816,Z1816⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6818 u70 70),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4056 u15 15) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z5047 u15 15),Z1137,Z1137⟩,⟨(R u57 Z2091 57),(R Z5990 u70 70),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2946,(R Z7033 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z464,Z4281,Z464,Z464⟩,⟨Z1364,Z5323,Z1364,Z1364⟩,⟨(R Z2321 u61 61),Z6302,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3259,(R Z7254 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z641,(R Z4557 u106 106),Z641,Z641⟩,⟨(R u32 Z1555 32),Z5488,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,(R Z6557 u111 111),Z2585,Z2585⟩,⟨Z3501,Z7510,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7753 u64 64),(R u65 Z25 65)⟩,⟨(R Z964 u87 87),(R Z4957 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5775 u106 106),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2834 117),(R (R Z6853 u70 70) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4098 u15 15),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1242 57),(R Z5215 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2156,Z6058,Z2156,Z2156⟩,⟨(R u57 Z3015 57),Z7109,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z535,Z4314,Z535,Z535⟩,⟨Z1388,(R Z5373 u106 106),Z1388,Z1388⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6370,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3339,Z7353,Z3339,Z3339⟩⟩,⟨⟨(R u78 (R Z703 u70 70) 78),Z4592,(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5541,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2658,(R Z6618 u111 111),Z2658,Z2658⟩,⟨Z3579,(R Z7585 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R Z7781 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5002 u15 15) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5813,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 Z2902 104),Z6930,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z334,(R Z4198 u87 87),Z334,Z334⟩,⟨Z1302,(R Z5260 u87 87),Z1302,Z1302⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R u124 Z3091 124),(R Z7144 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4380,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1435 124),Z5407,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2455,(R Z6446 u64 64),Z2455,Z2455⟩,⟨Z3385,Z7426,Z3385,Z3385⟩⟩,⟨⟨(R Z756 u111 111),Z4646,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2696,(R Z6712 u64 64),Z2696,Z2696⟩,⟨Z3620,Z7641,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R Z7832 u64 64),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5023 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5849,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u121 Z2930 121),Z6978,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4236 u87 87),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1329,(R Z5287 u87 87),Z1329,Z1329⟩,⟨(R Z2266 u60 60),Z6226,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7203,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4405,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1495,(R Z5464 u106 106),Z1495,Z1495⟩,⟨Z2499,Z6498,Z2499,Z2499⟩,⟨Z3443,Z7457,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),Z4692,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z5713 u106 106),Z1771,Z1771⟩,⟨(R u53 Z2726 53),(R Z6764 u70 70),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3710,Z7678,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z7733,(R u1 Z12 1)⟩,⟨Z922,(R Z4941 u15 15),Z922,Z922⟩,⟨(R u4 Z1827 4),(R Z5757 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,(R Z6825 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z173 68),(R Z4064 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,(R Z5194 u87 87),Z1155,Z1155⟩,⟨(R u121 Z2123 121),(R Z6010 u70 70),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z7041,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4288,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,Z5331,Z1370,Z1370⟩,⟨(R Z2342 u111 111),Z6314,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u124 Z3295 124),(R Z7264 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4564 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1562 32),Z5494,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2608 u118 118),(R Z6565 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3536,Z7522,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R Z7763 u111 111),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R Z4961 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u53 Z1885 53),(R Z5785 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),(R (R (R Z6882 u64 64) u70 70) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z281,(R Z4106 u15 15),Z281,Z281⟩,⟨(R u121 Z1270 121),(R Z5221 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2161,(R Z6090 u111 111),Z2161,Z2161⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7117 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z543,Z4336,Z543,Z543⟩,⟨Z1392,(R Z5378 u106 106),Z1392,Z1392⟩,⟨Z2404,Z6394,Z2404,Z2404⟩,⟨Z3353,(R Z7367 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z734,Z4605,Z734,Z734⟩,⟨(R u32 Z1609 32),(R Z5545 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2662,Z6634,Z2662,Z2662⟩,⟨Z3586,Z7593,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R Z7791 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5006 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,Z5822,Z1995,Z1995⟩,⟨(R Z2907 u118 118),Z6942,(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4214 u87 87) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,(R Z5267 u87 87),Z1311,Z1311⟩,⟨Z2235,(R Z6158 u111 111),Z2235,Z2235⟩,⟨(R u124 Z3095 124),(R Z7157 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4385,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,Z5423,Z1450,Z1450⟩,⟨(R (R Z2475 u40 40) u64 64),Z6454,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3413,(R Z7431 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u32 Z778 32),Z4653,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1700 65),Z5567,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2700 124),(R (R Z6728 u70 70) u111 111),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3637,(R Z7651 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R (R Z7850 u64 64) u111 111),(R u4 Z157 4)⟩,⟨(R u86 Z1103 86),(R Z5029 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u104 Z2066 104),Z5865,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u121 Z2934 121),Z6988,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4252 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5293 u87 87),Z1336,Z1336⟩,⟨(R u124 Z2276 124),Z6246,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7224 u111 111),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z627 78),Z4420,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1499,(R Z5469 u106 106),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6522 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,Z7466,Z3469,Z3469⟩⟩,⟨⟨Z859,Z4718,Z859,Z859⟩,⟨Z1789,Z5721,Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z6780 u70 70),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,(R Z7684 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R Z7738 u111 111),(R u1 Z16 1)⟩,⟨Z938,(R Z4945 u15 15),Z938,Z938⟩,⟨(R u4 Z1838 4),(R Z5763 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),(R Z6831 u70 70),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4068 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),(R Z5201 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2131 u106 106),(R (R Z6028 u64 64) u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7067 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z517,Z4293,Z517,Z517⟩,⟨Z1375,Z5335,Z1375,Z1375⟩,⟨(R Z2347 u111 111),Z6334,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7287 u111 111),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4569 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1571,Z5502,Z1571,Z1571⟩,⟨Z2632,Z6582,Z2632,Z2632⟩,⟨Z3543,(R (R Z7565 u64 64) u111 111),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R (R Z7767 u64 64) u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z4969 u15 15) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5797,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R Z2881 u64 64),(R Z6900 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4120 u15 15),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1277 121),(R Z5227 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6110,Z2196,Z2196⟩,⟨(R u121 Z3039 121),(R Z7127 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4346,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1405 32),Z5389,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2412,Z6406,Z2412,Z2412⟩,⟨Z3372,(R (R Z7396 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z742,Z4625,Z742,Z742⟩,⟨(R u32 Z1617 32),Z5551,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2667,(R Z6652 u64 64),Z2667,Z2667⟩,⟨Z3593,(R Z7602 u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R Z7796 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5013 u15 15) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2007 104),Z5828,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2918 57),Z6957,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4221 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R (R Z5273 u87 87) u106 106),Z1316,Z1316⟩,⟨Z2239,Z6174,Z2239,Z2239⟩,⟨(R u124 Z3099 124),(R Z7172 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4390,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u61 61),Z5427,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u104 Z2491 104),Z6474,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3420,(R Z7441 u111 111),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z788 78),Z4672,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1735 u38 38),Z5573,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2707 124),(R Z6736 u70 70),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3644,(R Z7659 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3934 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5035 u15 15),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5962 u70 70),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u121 Z2938 121),(R Z6998 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4258,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R Z5299 u87 87),Z1340,Z1340⟩,⟨(R Z2290 u106 106),Z6262,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7235 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4524,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u62 Z1507 62),Z5475,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6533,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3473,(R Z7473 u64 64),Z3473,Z3473⟩⟩,⟨⟨Z888,(R (R Z4923 u15 15) u87 87),Z888,Z888⟩,⟨Z1797,Z5728,Z1797,Z1797⟩,⟨(R u117 Z2743 117),(R Z6789 u70 70),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,Z7688,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z7747 u64 64),(R u65 Z21 65)⟩,⟨Z945,(R Z4951 u15 15),Z945,Z945⟩,⟨(R u68 Z1854 68),(R Z5769 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z6839 u70 70),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4088 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1224 86),(R Z5211 u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2149,Z6042,Z2149,Z2149⟩,⟨(R u57 Z3011 57),(R Z7081 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z526,Z4298,Z526,Z526⟩,⟨Z1381,Z5365,Z1381,Z1381⟩,⟨(R u62 Z2354 62),(R Z6348 u64 64),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3325,(R Z7292 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u78 (R Z699 u70 70) 78),(R Z4585 u106 106),(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨Z1598,Z5534,Z1598,Z1598⟩,⟨Z2645,(R Z6600 u64 64),Z2645,Z2645⟩,⟨Z3570,Z7576,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,(R Z7773 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4973 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5803,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u104 Z2891 104),Z6906,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z329,(R Z4193 u87 87),Z329,Z329⟩,⟨Z1288,(R Z5231 u87 87),Z1288,Z1288⟩,⟨Z2210,Z6126,Z2210,Z2210⟩,⟨(R u124 Z3085 124),Z7137,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4356,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1423,Z5396,Z1423,Z1423⟩,⟨(R Z2423 u15 15),Z6418,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3378,Z7411,Z3378,Z3378⟩⟩,⟨⟨Z752,Z4632,Z752,Z752⟩,⟨(R (R u32 Z1628 32) u64 64),Z5555,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2691 u60 60),(R Z6688 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3613,(R Z7629 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3878,(R Z7817 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z5017 u15 15) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2029 u111 111),Z5839,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2926 57),(R Z6970 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4228 u87 87),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1322,(R Z5280 u87 87),Z1322,Z1322⟩,⟨Z2243,Z6202,Z2243,Z2243⟩,⟨(R u124 Z3103 124),Z7190,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨Z1475,Z5457,Z1475,Z1475⟩,⟨(R u104 Z2495 104),(R Z6490 u64 64),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3427,Z7448,Z3427,Z3427⟩⟩,⟨⟨(R Z809 u96 96),Z4677,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u102 Z1750 102),Z5583,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2721 53),(R (R Z6747 u64 64) u70 70),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,(R Z7666 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3958,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u118 118),(R Z5041 u15 15),(R (R u86 (R Z1128 u70 70) 86) u118 118),(R (R u86 (R Z1128 u70 70) 86) u118 118)⟩,⟨(R u104 Z2081 104),(R Z5978 u70 70),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R Z4274 u106 106),Z440,Z440⟩,⟨Z1349,(R Z5309 u87 87),Z1349,Z1349⟩,⟨(R Z2316 u61 61),(R Z6290 u64 64),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3237 u61 61),Z7246,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z637,Z4550,Z637,Z637⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5482,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2576,Z6541,Z2576,Z2576⟩,⟨Z3493,(R (R Z7487 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z4929 u15 15) u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1808,Z5737,Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R Z6795 u70 70),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,Z7703,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3753,(R Z7729 u64 64),(R u1 Z8 1)⟩,⟨(R u86 Z908 86),(R (R Z4936 u15 15) u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨(R u53 Z2754 53),(R Z6819 u70 70),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4058 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z5050 u15 15),Z1146,Z1146⟩,⟨(R u57 Z2093 57),(R Z5994 u70 70),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7035 u64 64) u111 111),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R Z466 u14 14),Z4282,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1367,Z5326,Z1367,Z1367⟩,⟨Z2326,Z6306,Z2326,Z2326⟩,⟨(R Z3260 u111 111),(R Z7256 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z651,(R Z4558 u106 106),Z651,Z651⟩,⟨(R u32 Z1557 32),Z5489,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2601,(R Z6558 u111 111),Z2601,Z2601⟩,⟨Z3503,(R Z7511 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,Z7759,(R u65 Z26 65)⟩,⟨(R Z966 u87 87),(R Z4958 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5778 u106 106),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2835 117),(R (R Z6855 u64 64) u70 70),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4100 u15 15),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u57 Z1248 57),(R Z5216 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6061,Z2157,Z2157⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7111,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z538,Z4316,Z538,Z538⟩,⟨Z1389,(R Z5374 u106 106),Z1389,Z1389⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6374,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3341,(R Z7361 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 (R Z704 u70 70) 78),Z4600,(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5542 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2659,Z6622,Z2659,Z2659⟩,⟨Z3581,Z7586,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,Z7787,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5003 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5817,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2903,(R Z6931 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z335 4),(R Z4200 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R Z5261 u87 87),Z1305,Z1305⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨(R u124 Z3092 124),Z7145,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4381 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1436 124),Z5408,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2458,(R Z6448 u64 64),Z2458,Z2458⟩,⟨Z3386,Z7427,Z3386,Z3386⟩⟩,⟨⟨(R Z757 u111 111),Z4648,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2697 124),(R Z6716 u70 70),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3632,(R Z7642 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R Z7843 u111 111),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5024 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u104 Z2061 104),Z5853,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2931 121),Z6980,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4238 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R Z5288 u87 87),Z1330,Z1330⟩,⟨(R Z2267 u60 60),(R Z6230 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u62 Z3175 62),Z7215,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4406,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1496,(R Z5465 u106 106),Z1496,Z1496⟩,⟨(R u104 Z2500 104),Z6502,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3445,(R Z7458 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z4696,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5716 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z6767 u70 70),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3713,(R Z7679 u111 111),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7734,(R u1 Z13 1)⟩,⟨Z926,(R (R Z4942 u15 15) u106 106),Z926,Z926⟩,⟨(R u4 Z1828 4),(R Z5760 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),(R (R Z6828 u64 64) u70 70),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4065 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5197 u87 87),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R (R Z6018 u70 70) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z7042,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,Z4290,Z493,Z493⟩,⟨Z1372,Z5332,Z1372,Z1372⟩,⟨(R Z2344 u111 111),Z6318,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u124 Z3296 124),(R Z7275 u111 111),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4565 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1564,Z5495,Z1564,Z1564⟩,⟨(R Z2611 u118 118),(R Z6566 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3538,(R Z7530 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,Z7764,(R u65 Z30 65)⟩,⟨Z970,(R Z4962 u15 15),Z970,Z970⟩,⟨(R u53 Z1891 53),Z5789,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2857 u87 87),(R (R Z6883 u64 64) u70 70),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4108 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5224 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2162,Z6094,Z2162,Z2162⟩,⟨(R u121 Z3036 121),Z7119,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z544,Z4337,Z544,Z544⟩,⟨Z1393,(R Z5381 u106 106),Z1393,Z1393⟩,⟨Z2406,(R Z6398 u64 64),Z2406,Z2406⟩,⟨Z3355,(R Z7369 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z736,Z4620,Z736,Z736⟩,⟨(R u32 Z1611 32),(R Z5546 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2663,(R Z6642 u111 111),Z2663,Z2663⟩,⟨Z3587,(R Z7594 u111 111),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R Z7793 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5007 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u40 40),Z5823,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2914 57),Z6944,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4216 u87 87) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R (R Z5269 u87 87) u106 106),Z1313,Z1313⟩,⟨(R Z2236 u111 111),Z6162,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3096 124),(R Z7169 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4386,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1461,Z5424,Z1461,Z1461⟩,⟨(R Z2477 u64 64),Z6458,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3415,Z7432,Z3415,Z3415⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4656,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1706,Z5568,Z1706,Z1706⟩,⟨(R u124 Z2701 124),(R (R Z6730 u64 64) u70 70),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3639,Z7656,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3898 u15 15),(R Z7851 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1104 86),(R Z5030 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5914,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z2935 121),Z6990,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4254,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z5294 u87 87),Z1337,Z1337⟩,⟨(R u124 Z2278 124),Z6250,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7227,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4513 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1500,(R Z5472 u106 106),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6526,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,(R Z7467 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z864,Z4720,Z864,Z864⟩,⟨Z1790,Z5724,Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z6781 u70 70),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,(R Z7685 u111 111),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,Z7739,(R u1 Z17 1)⟩,⟨Z940,(R Z4946 u15 15),Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z5764 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z6832 u70 70),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4080 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),(R Z5204 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2143,Z6030,Z2143,Z2143⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4294,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1377,Z5336,Z1377,Z1377⟩,⟨Z2348,(R Z6338 u111 111),Z2348,Z2348⟩,⟨Z3317,(R Z7289 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z691 78),(R Z4570 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1591,Z5505,Z1591,Z1591⟩,⟨Z2634,(R Z6590 u111 111),Z2634,Z2634⟩,⟨Z3550,Z7567,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R Z7768 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z4970 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5798,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6902,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z316,(R Z4189 u87 87),Z316,Z316⟩,⟨(R u121 Z1279 121),(R Z5228 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u121 Z3040 121),Z7128,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4350,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1406 32),Z5390,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2413,Z6409,Z2413,Z2413⟩,⟨Z3373,(R Z7397 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z743,Z4626,Z743,Z743⟩,⟨(R u32 Z1618 32),Z5552,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2672,(R Z6678 u111 111),Z2672,Z2672⟩,⟨Z3594,(R Z7604 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R Z7802 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5014 u15 15) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2009 104),Z5831,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u57 Z2920 57),(R Z6958 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4222 u87 87),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1317,(R (R Z5276 u87 87) u106 106),Z1317,Z1317⟩,⟨(R Z2240 u111 111),Z6190,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3100 124),Z7176,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4392,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1471 u61 61),Z5430,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2492,Z6478,Z2492,Z2492⟩,⟨Z3422,Z7442,Z3422,Z3422⟩⟩,⟨⟨Z793,Z4673,Z793,Z793⟩,⟨Z1736,Z5576,Z1736,Z1736⟩,⟨(R u124 Z2709 124),(R Z6740 u70 70),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3645,Z7660,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3935 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),(R Z5036 u15 15),(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5966 u70 70),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u121 Z2939 121),(R Z7000 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4260,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5302 u87 87),Z1341,Z1341⟩,⟨Z2295,Z6266,Z2295,Z2295⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7237 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4528,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5477,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6534,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,(R Z7482 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4926 u15 15) u87 87),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1799,Z5731,Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z6791 u70 70),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3730,Z7693,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7749,(R u65 Z22 65)⟩,⟨Z947,(R Z4952 u15 15),Z947,Z947⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5770 u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2821 53),(R Z6844 u70 70),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4089 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5212 u87 87) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨(R u57 Z3012 57),Z7086,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z529,Z4300,Z529,Z529⟩,⟨Z1384,Z5366,Z1384,Z1384⟩,⟨(R u62 Z2360 62),Z6350,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3327,Z7295,Z3327,Z3327⟩⟩,⟨⟨(R u78 (R Z700 u70 70) 78),(R Z4586 u106 106),(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5535,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2646,Z6602,Z2646,Z2646⟩,⟨Z3574,(R Z7577 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R Z7775 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4974 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5806,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u104 Z2893 104),Z6910,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4194 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1296,(R Z5234 u87 87),Z1296,Z1296⟩,⟨Z2211,Z6129,Z2211,Z2211⟩,⟨(R u124 Z3086 124),Z7140,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4366,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1424 124),Z5398,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2425 u15 15),Z6422,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3380,Z7421,Z3380,Z3380⟩⟩,⟨⟨(R Z753 u111 111),Z4634,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5558,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2692 u60 60),(R Z6700 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3614,(R Z7632 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,Z7823,(R u4 Z147 4)⟩,⟨(R u53 Z1041 53),(R (R Z5020 u15 15) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5842,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u57 Z2927 57),Z6971,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,(R Z4230 u87 87),Z387,Z387⟩,⟨Z1325,(R Z5281 u87 87),Z1325,Z1325⟩,⟨Z2249,Z6206,Z2249,Z2249⟩,⟨(R u124 Z3104 124),Z7191,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨Z1476,Z5458,Z1476,Z1476⟩,⟨Z2496,(R Z6492 u64 64),Z2496,Z2496⟩,⟨Z3428,Z7449,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z4678,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5708 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R Z6749 u70 70),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3682,Z7669,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4053 u15 15) u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R Z5042 u15 15),Z1132,Z1132⟩,⟨Z2083,(R Z5982 u70 70),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7015 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z456,(R Z4275 u106 106),Z456,Z456⟩,⟨Z1358,Z5313,Z1358,Z1358⟩,⟨(R Z2318 u61 61),(R Z6292 u64 64),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3244,Z7248,Z3244,Z3244⟩⟩,⟨⟨Z638,Z4552,Z638,Z638⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5483,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2581,Z6549,Z2581,Z2581⟩,⟨Z3495,(R Z7488 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z899,(R (R Z4930 u15 15) u87 87),Z899,Z899⟩,⟨Z1813,Z5739,Z1813,Z1813⟩,⟨(R u117 Z2749 117),(R (R Z6805 u64 64) u70 70),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,(R Z7704 u64 64),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7730 u111 111),(R u1 Z9 1)⟩,⟨Z914,(R Z4937 u15 15),Z914,Z914⟩,⟨Z1818,(R Z5753 u106 106),Z1818,Z1818⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6821 u70 70),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4060 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R Z5053 u15 15),Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R Z5998 u70 70),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7036 u64 64),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u78 Z472 78),Z4284,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1368,Z5329,Z1368,Z1368⟩,⟨Z2328,Z6309,Z2328,Z2328⟩,⟨(R Z3261 u111 111),Z7261,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4560 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1558 32),Z5490,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2602,Z6561,Z2602,Z2602⟩,⟨Z3505,Z7513,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R Z7760 u111 111),(R u65 Z27 65)⟩,⟨Z967,(R Z4959 u15 15),Z967,Z967⟩,⟨(R u68 Z1864 68),(R Z5779 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R (R Z6868 u64 64) u70 70),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),(R Z4104 u15 15),(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u121 Z1265 121),(R Z5217 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2158,Z6070,Z2158,Z2158⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7114,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z540,Z4328,Z540,Z540⟩,⟨Z1390,(R Z5375 u106 106),Z1390,Z1390⟩,⟨Z2402,Z6382,Z2402,Z2402⟩,⟨Z3351,Z7363,Z3351,Z3351⟩⟩,⟨⟨Z732,Z4602,Z732,Z732⟩,⟨(R u32 Z1607 32),(R Z5543 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2660,(R Z6626 u64 64),Z2660,Z2660⟩,⟨Z3582,(R Z7587 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3841,(R Z7788 u111 111),Z88⟩,⟨(R u68 Z1004 68),(R Z5004 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5818,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u104 Z2904 104),Z6934,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4210 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1309,(R Z5263 u87 87),Z1309,Z1309⟩,⟨Z2225,Z6150,Z2225,Z2225⟩,⟨(R u124 Z3093 124),(R Z7151 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4382 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1441 u96 96),Z5414,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2461,Z6450,Z2461,Z2461⟩,⟨Z3390,Z7429,Z3390,Z3390⟩⟩,⟨⟨Z758,Z4650,Z758,Z758⟩,⟨(R u65 Z1694 65),Z5565,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,(R Z6719 u70 70),Z2698,Z2698⟩,⟨Z3633,Z7643,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,(R Z7845 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z5025 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2064 104),Z5856,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2932 121),(R Z6981 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R Z5291 u87 87),Z1331,Z1331⟩,⟨(R Z2268 u60 60),(R Z6232 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7217,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4408,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1497,(R Z5466 u106 106),Z1497,Z1497⟩,⟨(R Z2503 u111 111),Z6506,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3446,(R Z7460 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z4706,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z5717,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R (R Z6778 u64 64) u70 70),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3715,(R Z7681 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z7736,(R u1 Z14 1)⟩,⟨Z928,(R Z4943 u15 15),Z928,Z928⟩,⟨(R u4 Z1833 4),(R Z5761 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),(R Z6829 u70 70),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z175,(R Z4066 u15 15),Z175,Z175⟩,⟨Z1189,(R (R Z5198 u87 87) u106 106),Z1189,Z1189⟩,⟨(R u121 Z2126 121),(R Z6022 u70 70),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),(R Z7052 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4291,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1373,Z5333,Z1373,Z1373⟩,⟨(R Z2345 u111 111),Z6322,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3298,Z7276,Z3298,Z3298⟩⟩,⟨⟨(R u78 Z685 78),(R Z4566 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1566,Z5498,Z1566,Z1566⟩,⟨Z2613,(R Z6568 u64 64),Z2613,Z2613⟩,⟨Z3539,(R Z7545 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R Z7765 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z4965 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5792,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2859,Z6889,Z2859,Z2859⟩⟩,⟨⟨(R Z303 u15 15),(R Z4117 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1274 121),(R (R Z5225 u87 87) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z6098 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z7124,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z545,Z4340,Z545,Z545⟩,⟨Z1394,Z5382,Z1394,Z1394⟩,⟨Z2407,(R Z6400 u64 64),Z2407,Z2407⟩,⟨Z3357,(R Z7382 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z737,Z4622,Z737,Z737⟩,⟨(R u32 Z1612 32),(R Z5547 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,Z6646,Z2665,Z2665⟩,⟨Z3589,(R Z7596 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R Z7794 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5008 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2001 u40 40),Z5824,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2916 57),(R Z6945 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4218 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1314,(R (R Z5270 u87 87) u106 106),Z1314,Z1314⟩,⟨(R Z2237 u111 111),(R Z6166 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3097 124),(R Z7170 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4388,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1464,Z5425,Z1464,Z1464⟩,⟨(R (R Z2478 u40 40) u64 64),Z6462,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3417,(R Z7433 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z785 78),Z4660,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R u124 Z2703 124),(R Z6733 u70 70),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3641,(R Z7657 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3910,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1107 86),(R Z5031 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5954 u70 70),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z2936 121),(R Z6991 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4256,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z5297 u87 87),Z1338,Z1338⟩,⟨(R u124 Z2285 124),Z6253,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7229,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4514 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1501 32),Z5473,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,Z7470,Z3471,Z3471⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4921 u15 15) u87 87),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1791,Z5725,Z1791,Z1791⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6782 u70 70),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3726,(R (R Z7686 u64 64) u111 111),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R Z7740 u64 64),(R u1 Z18 1)⟩,⟨Z941,(R Z4947 u15 15),Z941,Z941⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5767 u106 106),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2818 53),(R Z6837 u70 70),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4081 u15 15) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1205 u22 22),(R Z5207 u87 87),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨Z2999,Z7071,Z2999,Z2999⟩⟩,⟨⟨(R Z519 u15 15),Z4296,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1378,Z5339,Z1378,Z1378⟩,⟨Z2349,Z6342,Z2349,Z2349⟩,⟨Z3319,(R Z7290 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z694 78),(R Z4573 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1592,(R Z5532 u106 106),Z1592,Z1592⟩,⟨Z2635,(R Z6592 u111 111),Z2635,Z2635⟩,⟨Z3563,Z7568,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z7771,Z35⟩,⟨(R u4 Z982 4),(R Z4971 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5801,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6904,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z322,(R Z4190 u87 87),Z322,Z322⟩,⟨(R u121 Z1280 121),(R Z5229 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨(R u121 Z3041 121),(R Z7134 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4352,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),Z5392,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2415,Z6410,Z2415,Z2415⟩,⟨Z3375,Z7399,Z3375,Z3375⟩⟩,⟨⟨Z745,Z4628,Z745,Z745⟩,⟨(R u32 Z1620 32),Z5553,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2678,Z6682,Z2678,Z2678⟩,⟨Z3595,(R Z7617 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R Z7814 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,(R (R Z5015 u15 15) u106 106),Z1018,Z1018⟩,⟨(R u104 Z2010 104),Z5834,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u57 Z2921 57),Z6961,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4224 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R Z5277 u87 87),Z1319,Z1319⟩,⟨(R Z2241 u111 111),Z6193,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3101 124),Z7179,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4394,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1472 u61 61),Z5455,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2493,Z6486,Z2493,Z2493⟩,⟨Z3424,(R Z7443 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z797 78),Z4674,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1737 u38 38),Z5577,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 Z2710 124),(R (R Z6745 u70 70) u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3647,(R Z7664 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3942,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u118 118),(R Z5037 u15 15),(R (R u86 (R Z1126 u70 70) 86) u118 118),(R (R u86 (R Z1126 u70 70) 86) u118 118)⟩,⟨(R u104 Z2073 104),(R Z5970 u70 70),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2940 121),Z7005,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4270,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,(R Z5303 u87 87),Z1346,Z1346⟩,⟨Z2299,(R Z6282 u111 111),Z2299,Z2299⟩,⟨(R (R Z3234 u61 61) u64 64),Z7238,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4536,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u86 Z1531 86),Z5480,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6537,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R Z7483 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u86 Z891 86),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1802,Z5733,Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R (R Z6792 u64 64) u70 70),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3732,(R Z7696 u64 64),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7750,(R u65 Z23 65)⟩,⟨Z952,(R Z4955 u15 15),Z952,Z952⟩,⟨(R u68 Z1859 68),(R Z5773 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R (R Z6847 u64 64) u70 70),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4092 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,(R Z5213 u87 87),Z1235,Z1235⟩,⟨Z2154,Z6050,Z2154,Z2154⟩,⟨(R u57 Z3013 57),(R Z7094 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z531,Z4310,Z531,Z531⟩,⟨Z1386,Z5369,Z1386,Z1386⟩,⟨(R u102 Z2376 102),Z6354,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3331,(R Z7306 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z701 78),(R Z4588 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5537,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2648,Z6610,Z2648,Z2648⟩,⟨Z3575,Z7578,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,Z7778,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4975 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5807,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2894,(R Z6916 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z332 u87 87),(R Z4195 u87 87),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1299,(R (R Z5258 u87 87) u106 106),Z1299,Z1299⟩,⟨Z2212,Z6130,Z2212,Z2212⟩,⟨(R u124 Z3088 124),Z7141,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4368,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1429 124),Z5399,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2426 u15 15),Z6430,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3382,(R Z7422 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z754 u111 111),Z4636,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5559,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2693,(R (R Z6706 u64 64) u111 111),Z2693,Z2693⟩,⟨Z3615,Z7639,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3880,(R Z7829 u64 64),(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),(R Z5021 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5843,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u57 Z2928 57),Z6972,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4233 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R Z5284 u87 87),Z1326,Z1326⟩,⟨Z2255,Z6214,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7198,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z619,Z4402,Z619,Z619⟩,⟨Z1479,Z5460,Z1479,Z1479⟩,⟨(R u104 Z2497 104),Z6493,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3430,(R Z7450 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),Z4690,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5709 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z6752 u70 70),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3684,Z7671,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4054 u15 15) u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5043 u15 15),Z1134,Z1134⟩,⟨(R u57 Z2086 57),(R Z5986 u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7021 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4276 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1362,Z5321,Z1362,Z1362⟩,⟨(R Z2319 u61 61),Z6294,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3246,Z7250,Z3246,Z3246⟩⟩,⟨⟨Z639,(R Z4553 u106 106),Z639,Z639⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨Z2582,Z6550,Z2582,Z2582⟩,⟨Z3498,Z7492,Z3498,Z3498⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4931 u15 15) u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1814,Z5742,Z1814,Z1814⟩,⟨(R u117 Z2750 117),(R Z6806 u70 70),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3739,Z7714,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R (R Z7731 u64 64) u111 111),(R u1 Z11 1)⟩,⟨Z917,(R Z4938 u15 15),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5754 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6822 u70 70),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4062 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1152,(R Z5193 u87 87),Z1152,Z1152⟩,⟨(R u121 Z2121 121),(R Z6002 u70 70),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7038,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z478 78),Z4286,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1369,(R Z5330 u106 106),Z1369,Z1369⟩,⟨Z2330,Z6310,Z2330,Z2330⟩,⟨(R Z3263 u111 111),(R Z7262 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4562 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1560 32),Z5493,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2607 u118 118),Z6562,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3797,(R Z7762 u64 64),(R u65 Z28 65)⟩,⟨(R Z968 u87 87),(R Z4960 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1871,(R Z5782 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2844 117),(R (R Z6880 u64 64) u70 70),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),(R Z4105 u15 15),(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨(R u121 Z1268 121),(R Z5218 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,Z6086,Z2159,Z2159⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7115 u111 111),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z541,(R Z4329 u106 106),Z541,Z541⟩,⟨Z1391,(R Z5376 u106 106),Z1391,Z1391⟩,⟨Z2403,Z6386,Z2403,Z2403⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩,⟨⟨Z733,Z4604,Z733,Z733⟩,⟨(R u32 Z1608 32),(R Z5544 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2661,(R Z6628 u64 64),Z2661,Z2661⟩,⟨Z3585,Z7588,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R Z7790 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5005 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,Z5819,Z1977,Z1977⟩,⟨(R u104 Z2905 104),Z6938,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4213 u87 87) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R Z5264 u87 87),Z1310,Z1310⟩,⟨Z2230,Z6154,Z2230,Z2230⟩,⟨(R u124 Z3094 124),Z7156,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4384 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z5421 u106 106),Z1447,Z1447⟩,⟨Z2467,Z6453,Z2467,Z2467⟩,⟨Z3412,Z7430,Z3412,Z3412⟩⟩,⟨⟨(R u32 Z777 32),Z4652,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,(R Z6721 u70 70),Z2699,Z2699⟩,⟨Z3635,(R Z7649 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3885,(R (R Z7847 u64 64) u111 111),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z5028 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2065 104),Z5859,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u121 Z2933 121),Z6982,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4250 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,(R Z5292 u87 87),Z1335,Z1335⟩,⟨(R u124 Z2274 124),Z6234,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7220,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4418,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1498,(R Z5467 u106 106),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6518,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3447,Z7461,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z854 65),Z4708,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5718,Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R Z6779 u70 70),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3718,(R Z7682 u111 111),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7737,(R u1 Z15 1)⟩,⟨Z935,(R Z4944 u15 15),Z935,Z935⟩,⟨(R u4 Z1834 4),(R Z5762 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),(R Z6830 u70 70),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4067 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1191 32),(R Z5200 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2128 121),(R (R Z6026 u64 64) u70 70),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7066,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4292,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1374,Z5334,Z1374,Z1374⟩,⟨Z2346,Z6330,Z2346,Z2346⟩,⟨(R u124 Z3307 124),(R Z7277 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4567 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1568,Z5499,Z1568,Z1568⟩,⟨Z2623,Z6570,Z2623,Z2623⟩,⟨Z3540,(R Z7551 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R Z7766 u111 111),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z4968 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5795,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6899,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4118 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1276 121),(R Z5226 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z6100 u64 64),Z2194,Z2194⟩,⟨(R u121 Z3038 121),Z7126,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z546,Z4344,Z546,Z546⟩,⟨(R u32 Z1395 32),Z5383,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2409,Z6402,Z2409,Z2409⟩,⟨Z3359,(R Z7394 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z739,Z4624,Z739,Z739⟩,⟨(R u32 Z1614 32),(R Z5550 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,(R Z6650 u64 64),Z2666,Z2666⟩,⟨Z3591,Z7597,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R (R Z7795 u64 64) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5011 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z2004 104),Z5827,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2917 57),Z6947,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4220 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,(R (R Z5271 u87 87) u106 106),Z1315,Z1315⟩,⟨(R Z2238 u111 111),(R Z6168 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3098 124),(R (R Z7171 u64 64) u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4389,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u61 61),Z5426,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6466,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3418,Z7440,Z3418,Z3418⟩⟩,⟨⟨(R u78 Z786 78),Z4670,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1734 u38 38),Z5572,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2706 124),(R Z6734 u70 70),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3642,Z7658,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3918,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1113 86),(R Z5032 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5958 u70 70),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u121 Z2937 121),Z6992,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4257,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R Z5298 u87 87),Z1339,Z1339⟩,⟨(R u124 Z2287 124),Z6258,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3211,Z7234,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z631 78),(R Z4516 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5474,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6532 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,Z7472,Z3472,Z3472⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4922 u15 15) u87 87),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1796,Z5727,Z1796,Z1796⟩,⟨(R u117 Z2742 117),(R Z6783 u70 70),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,(R Z7687 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R Z7745 u111 111),(R u65 Z20 65)⟩,⟨Z943,(R Z4948 u15 15),Z943,Z943⟩,⟨(R u68 Z1853 68),(R Z5768 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R (R Z6838 u64 64) u70 70),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4084 u15 15) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1221 86),(R Z5208 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2147,Z6038,Z2147,Z2147⟩,⟨(R u57 Z3010 57),Z7078,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z525,Z4297,Z525,Z525⟩,⟨Z1379,Z5364,Z1379,Z1379⟩,⟨(R u62 Z2351 62),(R Z6346 u64 64),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,(R (R Z7291 u64 64) u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z697 78),(R Z4574 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1595,Z5533,Z1595,Z1595⟩,⟨Z2639,(R Z6598 u64 64),Z2639,Z2639⟩,⟨Z3566,(R Z7575 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,Z7772,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4972 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z5802,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6905,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4192 u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1282,(R Z5230 u87 87),Z1282,Z1282⟩,⟨Z2208,Z6122,Z2208,Z2208⟩,⟨(R u124 Z3084 124),(R Z7136 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4354,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1422,Z5393,Z1422,Z1422⟩,⟨Z2418,Z6414,Z2418,Z2418⟩,⟨Z3376,(R Z7410 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z748,Z4629,Z748,Z748⟩,⟨(R u32 Z1623 32),Z5554,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2690 u60 60),(R Z6686 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3596,(R Z7624 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3877,(R (R Z7816 u64 64) u111 111),(R u4 Z144 4)⟩,⟨Z1023,(R (R Z5016 u15 15) u106 106),Z1023,Z1023⟩,⟨(R u104 Z2013 104),Z5838,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2922 57),Z6964,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4226 u87 87),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1320,(R Z5278 u87 87),Z1320,Z1320⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨(R u124 Z3102 124),(R Z7187 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4396,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,Z5456,Z1474,Z1474⟩,⟨(R u104 Z2494 104),(R Z6489 u64 64),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3425,Z7444,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z799 78),Z4676,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u102 Z1744 102),Z5580,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2715,(R Z6746 u70 70),Z2715,Z2715⟩,⟨Z3649,Z7665,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3954,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u118 118),(R Z5038 u15 15),(R (R u86 (R Z1127 u70 70) 86) u118 118),(R (R u86 (R Z1127 u70 70) 86) u118 118)⟩,⟨(R u104 Z2076 104),(R Z5974 u70 70),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2941 121),(R Z7006 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,(R Z4273 u106 106),Z436,Z436⟩,⟨Z1347,(R Z5306 u87 87),Z1347,Z1347⟩,⟨Z2310,Z6286,Z2310,Z2310⟩,⟨(R (R Z3235 u61 61) u64 64),Z7244,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4537,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1532 78),Z5481,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2560,Z6538,Z2560,Z2560⟩,⟨Z3491,(R Z7485 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4928 u15 15) u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1803,Z5734,Z1803,Z1803⟩,⟨(R u117 Z2747 117),(R Z6794 u70 70),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R Z7702 u111 111),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,(R Z7751 u111 111),(R u65 Z24 65)⟩,⟨Z958,(R (R Z4956 u15 15) u106 106),Z958,Z958⟩,⟨(R u68 Z1860 68),(R Z5774 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2833 117),(R Z6852 u70 70),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z225 u70 70),(R Z4096 u15 15),(R Z225 u70 70),(R Z225 u70 70)⟩,⟨(R u57 Z1239 57),(R Z5214 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2155,Z6054,Z2155,Z2155⟩,⟨(R u57 Z3014 57),Z7107,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z532,Z4312,Z532,Z532⟩,⟨Z1387,Z5372,Z1387,Z1387⟩,⟨(R u78 Z2378 78),Z6361,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3337,(R Z7342 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 (R Z702 u70 70) 78),Z4589,(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R Z1602 u96 96),Z5538,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2649,Z6614,Z2649,Z2649⟩,⟨Z3577,Z7579,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R Z7779 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z4978 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5810,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u104 Z2895 104),Z6920,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4196 u87 87),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1300,(R Z5259 u87 87),Z1300,Z1300⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨(R u124 Z3090 124),(R Z7142 u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4378,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1430 124),Z5402,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨Z3384,Z7423,Z3384,Z3384⟩⟩,⟨⟨(R Z755 u111 111),Z4645,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨(R u124 Z2694 124),(R Z6710 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3619,(R Z7640 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R (R Z7831 u64 64) u111 111),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5022 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5846,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6974,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4234 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z5285 u87 87),Z1328,Z1328⟩,⟨Z2264,(R Z6222 u111 111),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4404,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1487,Z5463,Z1487,Z1487⟩,⟨(R u104 Z2498 104),Z6494,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3441,(R Z7452 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),Z4691,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z5710 u106 106),Z1770,Z1770⟩,⟨(R u53 Z2725 53),(R (R Z6763 u64 64) u70 70),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3707,(R Z7672 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4055 u15 15) u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5046 u15 15),Z1135,Z1135⟩,⟨(R u57 Z2089 57),(R Z5989 u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),(R Z7030 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4277,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1363,Z5322,Z1363,Z1363⟩,⟨(R Z2320 u61 61),Z6298,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3258 u111 111),Z7252,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z640,(R Z4556 u106 106),Z640,Z640⟩,⟨(R u32 Z1554 32),Z5487,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2583,Z6553,Z2583,Z2583⟩,⟨Z3500,Z7501,Z3500,Z3500⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4932 u15 15) u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1815,Z5743,Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R (R Z6817 u64 64) u70 70),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,(R Z7727 u111 111),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38205 ok38205)
