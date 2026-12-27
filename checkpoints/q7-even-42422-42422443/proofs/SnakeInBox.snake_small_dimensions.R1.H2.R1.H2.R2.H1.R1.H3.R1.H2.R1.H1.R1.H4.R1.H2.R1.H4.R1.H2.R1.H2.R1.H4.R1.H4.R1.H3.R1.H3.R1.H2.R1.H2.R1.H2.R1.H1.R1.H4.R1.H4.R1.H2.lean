import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s24548 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950321729614) (lf 90117) (lf 90117)) (node (lf 1532075) (lf 981886981401952314) (lf 1532075) (lf 1532075)) (node (lf 1080978823225868432) (lf 1022424879364341808) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121131061)) (node (node (lf 10403029131) (lf 8855247897879028072492) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740197) (lf 1008926169741606990) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510305367) (lf 7305586271203111387150) (lf 6510305367) (lf 6510305367)) (lf 3547567)) (node (node (lf 118209782145171) (lf 9297996781644673400884) (lf 118209782145171) (lf 118209782145171)) (node (lf 1024053) (lf 8855473106447699329120) (lf 1024053) (lf 1024053)) (node (lf 9076870068535266394310) (lf 1153022670011826202) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391829)) (node (node (lf 516119) (lf 1026920777310126134) (lf 516119) (lf 516119)) (node (lf 5973286981) (lf 1022407285298987028) (lf 5973286981) (lf 5973286981)) (lf 16980484325) (lf 3473791))) (node (node (node (lf 1204363) (lf 1135024762902249558) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 9298239979323086733370) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531287650886631444) (lf 1022424880303865918) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 7986798647)) (node (node (lf 13758734477) (lf 9371783753541599313964) (lf 13758734477) (lf 13758734477)) (node (lf 34638307581975) (lf 1144040757645852750) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523538511) (lf 7305658328797149446158) (lf 8523538511) (lf 8523538511)) (lf 3178773)) (node (node (lf 5973155865) (lf 8043744285419708792884) (lf 5973155865) (lf 5973155865)) (node (lf 17114325175) (lf 1144039658134372452) (lf 17114325175) (lf 17114325175)) (node (lf 66527500738633) (lf 7969822190140798730272) (lf 66527500738633) (lf 66527500738633)) (lf 3440993)) (node (node (lf 55528894341157) (lf 9371927874227233570870) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 1022425977131155478) (lf 5302231115) (lf 5302231115)) (lf 1958119) (lf 918833288956182580))) (node (node (node (lf 188423) (lf 1144037459580928096) (lf 188423) (lf 188423)) (node (lf 1071961176731336846) (lf 9371909871923351961676) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1108003719927611542) (lf 140751447810128) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1040507)) (node (node (lf 9731956877) (lf 8412697176895033917484) (lf 9731956877) (lf 9731956877)) (node (lf 9076626847213796245654) (lf 9298185951520720978006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821409) (lf 7231952420594004721684) (lf 17248821409) (lf 17248821409)) (lf 3162411)) (node (node (lf 12550627467) (lf 8486529193584326639668) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 1022405085738827788) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 7674674287159932289060) (lf 909411) (lf 909411)) (lf 3375473)) (node (node (lf 88859811120682653817520134) (lf 9372080996614564446262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531337228) (lf 1022407286104293408) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 141303419314385) (lf 100064484589622))) (node (node (node (lf 1187973) (lf 1144046255673950320) (lf 1187973) (lf 1187973)) (node (lf 3691421747) (lf 8855473095452583051340) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 7969714092754625363980) (lf 1794139) (lf 1794139)) (lf 1153061709118619886)) (node (node (lf 10403094675) (lf 9372080991117006307372) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 9298185953719744233562) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280644) (lf 1153009475603660822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973)) (node (node (lf 2214813711) (lf 7896044233139708969014) (lf 2214813711) (lf 2214813711)) (node (lf 56630687948871) (lf 1022405085873045518) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 7674701319752812838968) (lf 1663147) (lf 1663147)) (lf 3473785)) (node (node (lf 11342766245) (lf 1080966172667134010) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 1022424878559035428) (lf 1712209) (lf 1712209)) (lf 2007267) (lf 1144016568860000314)))) (node (node (node (node (lf 155659) (lf 138547525812302) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 8486511182484352008250) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 140752723509296) (lf 1728595) (lf 1728595)) (lf 7852564533)) (node (node (lf 11476885643) (lf 8043600165833586163756) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 119854821228622) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272591) (lf 5903651735997144842254) (lf 6510272591) (lf 6510272591)) (lf 3227913)) (node (node (lf 963870386017198214) (lf 8043699249423435006004) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564735) (lf 9372026976508780085344) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 1153040262198132762) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211609)) (node (node (lf 6509830169) (lf 1144014369366589494) (lf 6509830169) (lf 6509830169)) (node (lf 7047159881) (lf 1022424877485293588) (lf 7047159881) (lf 7047159881)) (lf 15906480301) (lf 918828890909671468))) (node (node (node (lf 1597587) (lf 1026940570868416602) (lf 1597587) (lf 1597587)) (node (lf 12819243179) (lf 9372080998813587701818) (lf 12819243179) (lf 12819243179)) (node (lf 5973401671) (lf 1022425980218163268) (lf 5973401671) (lf 5973401671)) (lf 17114783927)) (node (node (lf 79174434898054) (lf 8265060173910305767468) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015777091763) (lf 138546787582030) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913288357932333449294) (lf 1153025967741452302) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3326229)) (node (node (lf 14563877015) (lf 8265123228703135580212) (lf 14563877015) (lf 14563877015)) (node (lf 516129) (lf 1135033558257041510) (lf 516129) (lf 516129)) (node (lf 108807456308923179341512744) (lf 1153025968949411872) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375461)) (node (node (lf 99517145063587) (lf 9371954895824997842998) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698520779) (lf 140752723296278) (lf 14698520779) (lf 14698520779)) (lf 62129454063665) (lf 98964099989511))) (node (node (node (lf 1237127) (lf 1080989263820882020) (lf 1237127) (lf 1237127)) (node (lf 7583703081) (lf 981896877006602316) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769431) (lf 140752723837016) (lf 66526963769431) (lf 66526963769431)) (lf 2089211)) (node (node (lf 10805715085) (lf 9371927868729675431980) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 9298239994716249522262) (lf 66524279136309) (lf 66524279136309)) (node (lf 141302345375905) (lf 1153049057888632852) (lf 141302345375905) (lf 141302345375905)) (lf 3359031)) (node (node (lf 10805797013) (lf 9371972909123995729972) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 828739303894351884) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1153035864956862502) (lf 614443) (lf 614443)) (lf 3482023)) (node (node (lf 15503646887) (lf 8265060181606887161914) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 1022421579755667488) (lf 112713566560397) (lf 112713566560397)) (lf 9445818464107210014928) (lf 1144014369970962486))) (node (node (node (lf 1253521) (lf 138546787581959) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 9298239989218691383372) (lf 12148170915) (lf 12148170915)) (node (lf 14698504347) (lf 1153018271025725452) (lf 14698504347) (lf 14698504347)) (lf 1148555360443678910)) (node (node (lf 12013756563) (lf 8043600170231632674868) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 9371981937213971415130) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 1153025968278323222) (lf 134705812644005) (lf 134705812644005)) (lf 3162439)) (node (node (lf 4228128791) (lf 837769594302578742) (lf 4228128791) (lf 4228128791)) (node (lf 127008023044291) (lf 1022418280012775438) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 7969930289725995352120) (lf 7584194637) (lf 7584194637)) (lf 3219847)) (node (node (lf 11879653541) (lf 8043744288718243676218) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 140752723410980) (lf 62128917192781) (lf 62128917192781)) (lf 2023635) (lf 963882479503720524)))) (node (node (node (node (lf 548883) (lf 981902375571374166) (lf 548883) (lf 548883)) (node (lf 3288702989) (lf 9371954898024021098554) (lf 3288702989) (lf 3288702989)) (node (lf 14430134467) (lf 1022425979412856888) (lf 14430134467) (lf 14430134467)) (lf 16443547829)) (node (node (lf 9887652990688889487364) (lf 9371765739143089799212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002839869819446395028) (lf 1080987063388209230) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794703) (lf 6493974567954688507918) (lf 794703) (lf 794703)) (lf 3178765)) (node (node (lf 2214797335) (lf 981883680853704756) (lf 2214797335) (lf 2214797335)) (node (lf 516151) (lf 8855473108646722584676) (lf 516151) (lf 516151)) (node (lf 57731273498697) (lf 1153012774809681952) (lf 57731273498697) (lf 57731273498697)) (lf 3391835)) (node (node (lf 2617548835) (lf 963870383869182006) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1044959918052671508) (lf 15638012103) (lf 15638012103)) (lf 7584211023) (lf 1026915281966759980))) (node (node (node (lf 172037) (lf 1135026961925505114) (lf 172037) (lf 172037)) (node (lf 16040583345) (lf 1035940071326990412) (lf 16040583345) (lf 16040583345)) (node (lf 119311441649815) (lf 140752723673156) (lf 119311441649815) (lf 119311441649815)) (lf 66528440295513)) (node (node (lf 3288473615) (lf 1026915279751987244) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 8855419057754612645974) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 1153040261392826382) (lf 6510223393) (lf 6510223393)) (lf 3178789)) (node (node (lf 12416458905) (lf 981883682867068980) (lf 12416458905) (lf 12416458905)) (node (lf 466977) (lf 1144046255204139120) (lf 466977) (lf 466977)) (node (lf 132506789388489) (lf 7674737335355692335136) (lf 132506789388489) (lf 132506789388489)) (lf 3506533)) (node (node (lf 6641602578041397330052) (lf 9371972910223507357750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 981896882577490058) (lf 1022413882771505178) (lf 981896882577490058) (lf 981896882577490058)) (lf 13577312604388730732592) (lf 837769595174993974))) (node (node (node (lf 335889) (lf 1144039658604183652) (lf 335889) (lf 335889)) (node (lf 11879686289) (lf 8855446073854818779212) (lf 11879686289) (lf 11879686289)) (node (lf 123709622509769) (lf 7674485122781442850828) (lf 123709622509769) (lf 123709622509769)) (lf 1711436586065756268)) (node (node (lf 14027071633) (lf 9298167914032467279916) (lf 14027071633) (lf 14027071633)) (node (lf 94300641405253634983526424) (lf 8412724223781565628506) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 843875) (lf 7010456384819777716246) (lf 843875) (lf 843875)) (lf 3277113)) (node (node (lf 1269909) (lf 1080962874669400116) (lf 1269909) (lf 1269909)) (node (lf 125907840311491) (lf 1022425976460066828) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941707) (lf 1153025970023153712) (lf 1941707) (lf 1941707)) (lf 3424627)) (node (node (lf 3288670247) (lf 918836586618650682) (lf 3288670247) (lf 3288670247)) (node (lf 13758931085) (lf 1022435873407041568) (lf 13758931085) (lf 13758931085)) (lf 9445818464106941382832) (lf 981886982274367546))) (node (node (node (lf 1646745) (lf 1144052852743716988) (lf 1646745) (lf 1646745)) (node (lf 12282388627) (lf 9372081008709192351820) (lf 12282388627) (lf 12282388627)) (node (lf 1843419) (lf 1153035863212032012) (lf 1843419) (lf 1843419)) (lf 141304224686305)) (node (node (lf 10182836929063844724740) (lf 7527109350565335220276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998013082) (lf 1135026961187274842) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229092) (lf 1153049058022850582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375437)) (node (node (lf 1812127759) (lf 7896125297933001785398) (lf 1812127759) (lf 1812127759)) (node (lf 1035945575462789254) (lf 1022431474152505358) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693613) (lf 1153035866970128452) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 15637815465) (lf 8855401027962940342330) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461164236816) (lf 1022424878693253158) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859795) (lf 1135019265209892940)))) (node (node (node (node (lf 1138823) (lf 1035945571099918422) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 9298185936127558189114) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973368901) (lf 1044959920468590648) (lf 5973368901) (lf 5973368901)) (lf 8121147447)) (node (node (lf 9887797121270329483268) (lf 8264979109117012951084) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772796967) (lf 1035953265466703950) (lf 31339772796967) (lf 31339772796967)) (node (lf 745559) (lf 7969714093854136991758) (lf 745559) (lf 745559)) (lf 3293453)) (node (node (lf 3825410069) (lf 1080962874132250676) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705591) (lf 1080989262948466788) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500754985) (lf 7969786161343779700768) (lf 66527500754985) (lf 66527500754985)) (lf 3539291)) (node (node (lf 11476967587) (lf 8486484158687564480566) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 1022408384944848918) (lf 14564335817) (lf 14564335817)) (lf 16175194343) (lf 1135001673023848492))) (node (node (node (lf 1220741) (lf 1080987064797626464) (lf 1220741) (lf 1220741)) (node (lf 855780697633505422) (lf 8265105227498765598796) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 972895731106496662) (lf 1044959921408114758) (lf 972895731106496662) (lf 972895731106496662)) (lf 13872496543863466033208)) (node (node (lf 5435957261) (lf 8855401020266358947884) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 8855446079352376918102) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821465) (lf 6789122476433113088020) (lf 17248821465) (lf 17248821465)) (lf 3309861)) (node (node (lf 6107127819) (lf 8855446060660679245876) (lf 6107127819) (lf 6107127819)) (node (lf 4765294659) (lf 1022395190134030348) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 1153040262600785952) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309929)) (node (node (lf 8412526040113757855876) (lf 9298239977124063477814) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124497688531386436) (lf 1022425977399590938) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 141303419347177) (lf 963870384741597238))) (node (node (node (lf 1187975) (lf 1144040757645852677) (lf 1187975) (lf 1187975)) (node (lf 132503030833321) (lf 8855464088253328293964) (lf 132503030833321) (lf 132503030833321)) (node (lf 123159866687640) (lf 5682272791614206427148) (lf 123159866687640) (lf 123159866687640)) (lf 2089087)) (node (node (lf 1812111379) (lf 9371972904725949218860) (lf 1812111379) (lf 1812111379)) (node (lf 101717040857256) (lf 9371954915616207143002) (lf 101717040857256) (lf 101717040857256)) (node (lf 1859747) (lf 6789122477532624715798) (lf 1859747) (lf 1859747)) (lf 3309885)) (node (node (lf 1319053) (lf 1144013269855305780) (lf 1319053) (lf 1319053)) (node (lf 1026930679425286276) (lf 140752723214348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958059) (lf 7969930285327948841008) (lf 1958059) (lf 1958059)) (lf 3375481)) (node (node (lf 7046766629) (lf 981886979388588090) (lf 7046766629) (lf 7046766629)) (node (lf 7449747535) (lf 1022408385884373028) (lf 7449747535) (lf 7449747535)) (lf 679987) (lf 102263507845178))) (node (node (node (lf 1006739467) (lf 7896017206044386557996) (lf 1006739467) (lf 1006739467)) (node (lf 3825639461) (lf 1080981565829988430) (lf 3825639461) (lf 3825639461)) (node (lf 1843405) (lf 5682272792713718054926) (lf 1843405) (lf 1843405)) (lf 141304291786976)) (node (node (lf 1237015) (lf 8264979113515059462196) (lf 1237015) (lf 1237015)) (node (lf 483373) (lf 8855464099248444571744) (lf 483373) (lf 483373)) (node (lf 108203214782563847118798918) (lf 8560009910810986151962) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359)) (node (node (lf 221199) (lf 9298077847537477845046) (lf 221199) (lf 221199)) (node (lf 5436416071) (lf 140754333843470) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 1153040265822011472) (lf 16175177957) (lf 16175177957)) (lf 3359103)) (node (node (lf 1417387) (lf 8265123232001670463546) (lf 1417387) (lf 1417387)) (node (lf 132506252353737) (lf 1044959919260631078) (lf 132506252353737) (lf 132506252353737)) (lf 2007157) (lf 119855827861582))))) (node (node (node (node (node (lf 286725) (lf 131950455947342) (lf 286725) (lf 286725)) (node (lf 1400971) (lf 9298140900131284402234) (lf 1400971) (lf 1400971)) (node (lf 1080987069898653840) (lf 1022431476434206768) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8389566565)) (node (node (lf 13624254603) (lf 810742498980167724) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1026940568519524430) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510305359) (lf 7969669057857863204878) (lf 6510305359) (lf 6510305359)) (lf 3383707)) (node (node (lf 819738705199775878) (lf 9371783757939645825076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1024045) (lf 9298194964217533874272) (lf 1024045) (lf 1024045)) (node (lf 9076870068535266394278) (lf 7674701303260138422298) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597)) (node (node (lf 516111) (lf 1080963973643878454) (lf 516111) (lf 516111)) (node (lf 7047028805) (lf 1022413882368851988) (lf 7047028805) (lf 7047028805)) (lf 15906676941) (lf 810742499852582956))) (node (node (node (lf 1335435) (lf 1144031962157006934) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 9372026955618059157562) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531287650483863572) (lf 1022431477373730878) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 7986667575)) (node (node (lf 7527046280383705464964) (lf 918828887218683948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 131949449314382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712783) (lf 1153012773601722382) (lf 712783) (lf 712783)) (lf 3195157)) (node (node (lf 10268893333) (lf 963869284357554228) (lf 10268893333) (lf 10268893333)) (node (lf 139650796044470) (lf 9372081021903331885156) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500738601) (lf 8560118000500578123808) (lf 66527500738601) (lf 66527500738601)) (lf 3473761)) (node (node (lf 88253503491431971867082756) (lf 8412724203990356328502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 1022431474689376278) (lf 6107537483) (lf 6107537483)) (lf 2089199) (lf 1008905281637974068))) (node (node (node (lf 319495) (lf 1144037459715145824) (lf 319495) (lf 319495)) (node (lf 1071961176328683662) (lf 8265123241897275113548) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1777753) (lf 140752723771472) (lf 1777753) (lf 1777753)) (lf 1007707)) (node (node (lf 10805715087) (lf 8855419034664868462636) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 1035945570093285462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441489) (lf 7674674278363839266836) (lf 141302345441489) (lf 141302345441489)) (lf 3244331)) (node (node (lf 14698111115) (lf 8855464075059188760628) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 1022407284762116108) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 7969822192339821985828) (lf 909387) (lf 909387)) (lf 3408241)) (node (node (lf 10847144912192706764806) (lf 918836583800078394) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912724082885) (lf 1022408385615937568) (lf 114912724082885) (lf 114912724082885)) (lf 141303419314353) (lf 1135007170581987382))) (node (node (node (lf 1253509) (lf 1144046255808168048) (lf 1253509) (lf 1253509)) (node (lf 3959873587) (lf 1035940072535146572) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388194831515674) (lf 1153009474932572172) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9445881521099734106302)) (node (node (lf 10403111059) (lf 6863008549512073887796) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9371972930014716657754) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 1153012774138593302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 4228128795) (lf 8043618185729653817398) (lf 4228128795) (lf 4228128795)) (node (lf 98530627489893313900199942) (lf 1022407284896333838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 1153025970560024632) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506553)) (node (node (lf 11879653543) (lf 102262635085882) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 1022431475628900388) (lf 53331750412365) (lf 53331750412365)) (lf 2007251) (lf 1144016568389681159)))) (node (node (node (node (lf 286731) (lf 139646903238734) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 8855446063959214129210) (lf 24741897609229) (lf 24741897609229)) (node (lf 712787) (lf 140754334122032) (lf 712787) (lf 712787)) (lf 958517)) (node (node (lf 13624369291) (lf 8264961094718503436332) (lf 13624369291) (lf 13624369291)) (node (lf 828761849185206420) (lf 1135026961187029070) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8523620439) (lf 7010456380421731205134) (lf 8523620439) (lf 8523620439)) (lf 3260681)) (node (node (lf 963870385950048390) (lf 8265060178308352278580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228341815) (lf 1135030259722158176) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 1153049058291286042) (lf 1908841) (lf 1908841)) (lf 3277145)) (node (node (lf 15100813465) (lf 8043744286519220420662) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 1022425976996937748) (lf 13490512069) (lf 13490512069)) (lf 1957999) (lf 94566926106668))) (node (node (node (lf 1597603) (lf 1035947770123173978) (lf 1597603) (lf 1597603)) (node (lf 12819243175) (lf 963882476215320652) (lf 12819243175) (lf 12819243175)) (node (lf 5973401623) (lf 1022431477776384068) (lf 5973401623) (lf 5973401623)) (lf 16577781975)) (node (node (lf 1187857) (lf 9298077842039919706156) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 139646433427534) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 1153029266276384782) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 10805780629) (lf 8412697181293080428596) (lf 10805780629) (lf 10805780629)) (node (lf 4228325425) (lf 1144040757646000230) (lf 4228325425) (lf 4228325425)) (node (lf 108807751456828358694338600) (lf 7305793446681575456800) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391845)) (node (node (lf 99517413499043) (lf 8486529194683838267446) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980235) (lf 1022405086678351898) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510992464) (lf 1135006071070359604))) (node (node (node (lf 1368199) (lf 1080989263955099748) (lf 1368199) (lf 1368199)) (node (lf 7583703057) (lf 9298140910026889052236) (lf 7583703057) (lf 7583703057)) (node (lf 8120967257) (lf 140751984877656) (lf 8120967257) (lf 8120967257)) (lf 2056411)) (node (node (lf 11879456909) (lf 8412724198492798189612) (lf 11879456909) (lf 11879456909)) (node (lf 3825655833) (lf 1135024762164019286) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214162190496) (lf 5903651740395191353366) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3408183)) (node (node (lf 10805797005) (lf 8855473082258443518004) (lf 10805797005) (lf 10805797005)) (node (lf 6778626117) (lf 1022418279878557708) (lf 6778626117) (lf 6778626117)) (node (lf 109412288176133264657432618) (lf 7010591507102250238000) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506545)) (node (node (lf 8486322021408760414342) (lf 8412634134196832010298) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027432133) (lf 1022424878290599968) (lf 14027432133) (lf 14027432133)) (lf 9445818464107210014896) (lf 102263641718842))) (node (node (node (lf 1384593) (lf 138547525812344) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 9372026965513663807564) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 7231952416195958210572) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304359002353)) (node (node (lf 14161240211) (lf 8264961099116549947444) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 1080983765390327898) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 1153030366324899862) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)) (node (node (lf 270359) (lf 9297996782744185028662) (lf 270359) (lf 270359)) (node (lf 963880284776317062) (lf 1022421578547707918) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194605) (lf 1153035866164822072) (lf 7584194605) (lf 7584194605)) (lf 3375485)) (node (node (lf 12416524453) (lf 8265105217603160948794) (lf 12416524453) (lf 12416524453)) (node (lf 62127843418129) (lf 1022413883576811558) (lf 62127843418129) (lf 62127843418129)) (lf 2023603) (lf 1008918475777507404)))) (node (node (node (node (lf 548899) (lf 1008923973335646294) (lf 548899) (lf 548899)) (node (lf 3020201997) (lf 8486529196882861523002) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 1022431476971077688) (lf 14430134419) (lf 14430134419)) (lf 8523817079)) (node (node (lf 9887797105876965343236) (lf 837764093925867564) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098977826827436180) (lf 123153356161102) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1040481) (lf 6789122473134578204686) (lf 1040481) (lf 1040481)) (lf 3195149)) (node (node (lf 3825410071) (lf 1008905279020580916) (lf 3825410071) (lf 3825410071)) (node (lf 8523341879) (lf 1035953266674679908) (lf 8523341879) (lf 8523341879)) (node (lf 57731273498665) (lf 6789194540624220913696) (lf 57731273498665) (lf 57731273498665)) (lf 3440987)) (node (node (lf 2885984291) (lf 9298122883533751631926) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 140752723279892) (lf 14027399365) (lf 14027399365)) (lf 8523735143) (lf 1080958477495304236))) (node (node (node (lf 303109) (lf 1144034161046044762) (lf 303109) (lf 303109)) (node (lf 12819193999) (lf 1135019264605536332) (lf 12819193999) (lf 12819193999)) (node (lf 118211661586583) (lf 1022431477910601798) (lf 118211661586583) (lf 118211661586583)) (lf 66527500640313)) (node (node (lf 5435957263) (lf 1135001672419491884) (lf 5435957263) (lf 5435957263)) (node (lf 105015642841239) (lf 981902374564741206) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 1153049057485979662) (lf 53332287299617) (lf 53332287299617)) (lf 3195173)) (node (node (lf 14563942553) (lf 9298140896832749518900) (lf 14563942553) (lf 14563942553)) (node (lf 401441) (lf 9372081028500401651824) (lf 401441) (lf 401441)) (node (lf 1080992019110461640) (lf 1153030366995988512) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359079)) (node (node (lf 8412490009117514285188) (lf 1035927977907241014) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 1022418280818081818) (lf 1679437) (lf 1679437)) (lf 141303419363561) (lf 837769595309211702))) (node (node (node (lf 598033) (lf 1144039658738401380) (lf 598033) (lf 598033)) (node (lf 16174686381) (lf 9298167931624653324364) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509721) (lf 1152999579327774732) (lf 123709622509721) (lf 123709622509721)) (lf 17249050869)) (node (node (lf 14027202705) (lf 9371954890327439704108) (lf 14027202705) (lf 14027202705)) (node (lf 101717107974313) (lf 8855446081551400173658) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876195) (lf 8559982887014198624278) (lf 1876195) (lf 1876195)) (lf 3391803)) (node (node (lf 1269901) (lf 9298239976024551850036) (lf 1269901) (lf 1269901)) (node (lf 125907840344261) (lf 1022431474018287628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 7969876242132420296752) (lf 1941675) (lf 1941675)) (lf 3473779)) (node (node (lf 3825541159) (lf 9298077849736501100602) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 1044959918857977888) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818463007429755056) (lf 1026922978548154426))) (node (node (node (lf 1646761) (lf 1144052852877934716) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 981902372551442510) (lf 12550824099) (lf 12550824099)) (node (lf 16980336845) (lf 1153040261258608652) (lf 16980336845) (lf 16980336845)) (lf 141304291885296)) (node (node (lf 12147925139) (lf 837768491972378676) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 1144034160576233562) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003056068993060733092) (lf 6493974574551758274586) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440973)) (node (node (lf 4228079639) (lf 8043699250522946633782) (lf 4228079639) (lf 4228079639)) (node (lf 1035945575395639430) (lf 1022435872199081998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 1153040265016705092) (lf 8389501005) (lf 8389501005)) (lf 3473789)) (node (node (lf 15637881001) (lf 963872582892437562) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579145) (lf 1022425978204897318) (lf 132505178579145) (lf 132505178579145)) (lf 1859763) (lf 1144026464598868044)))) (node (node (node (node (lf 1204359) (lf 117656670634070) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 9371972912422530613306) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5570600981) (lf 140749837197368) (lf 5570600981) (lf 5570600981)) (lf 8523800679)) (node (node (lf 9731940491) (lf 8412553061706957799468) (lf 9731940491) (lf 9731940491)) (node (lf 34638441930791) (lf 1135032458745249870) (lf 34638441930791) (lf 34638441930791)) (node (lf 8523571279) (lf 8560009904213916385294) (lf 8523571279) (lf 8523571279)) (lf 3326221)) (node (node (lf 5972893717) (lf 98964100202548) (lf 5972893717) (lf 5972893717)) (node (lf 12819325111) (lf 9298240002412830916708) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642341) (lf 1153018272367902752) (lf 66528037642341) (lf 66528037642341)) (lf 3244383)) (node (node (lf 12013854883) (lf 8855419040162426601526) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 1022413882503069718) (lf 15638077641) (lf 15638077641)) (lf 17114734831) (lf 1144008872278605868))) (node (node (node (lf 1351813) (lf 1080987064931844192) (lf 1351813) (lf 1351813)) (node (lf 1071961176731369638) (lf 8855401037858544992332) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1108004270019068054) (lf 140752723689542) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 13872496543862660726840)) (node (node (lf 3288604689) (lf 963864886311043116) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 9298167937122211463254) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272225) (lf 1153009475469443092) (lf 15101272225) (lf 15101272225)) (lf 3162407)) (node (node (lf 6107389979) (lf 1008905280631341108) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 1022398488668962828) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 1153049058693939232) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359083)) (node (node (lf 1368103) (lf 9372026953419035902006) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 1022431474957811738) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 132507057856721) (lf 981884783251111990))) (node (node (node (lf 1253511) (lf 1144040758115811430) (lf 1253511) (lf 1253511)) (node (lf 132503030833297) (lf 1026932873280389196) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311374549144) (lf 5903633720499123699724) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529086)) (node (node (lf 1812127763) (lf 9371981911925203976236) (lf 1812127763) (lf 1812127763)) (node (lf 101717040857240) (lf 8486529214475047567450) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876069) (lf 7010483406417541988374) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 1220749) (lf 9372080995515052818484) (lf 1220749) (lf 1220749)) (node (lf 1026932878448541828) (lf 1022398488803180558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859787) (lf 1153035865627951152) (lf 1859787) (lf 1859787)) (lf 3408249)) (node (node (lf 3825606697) (lf 1008908577555464250) (lf 3825606697) (lf 3825606697)) (node (lf 5436465167) (lf 1022413883442593828) (lf 5436465167) (lf 5436465167)) (lf 111830139851395718072385586) (lf 1135009369605242938))) (node (node (node (lf 1812045835) (lf 8043591158634331406380) (lf 1812045835) (lf 1812045835)) (node (lf 3825639445) (lf 117655797940302) (lf 3825639445) (lf 3825639445)) (node (lf 2072801) (lf 5903633721598635327502) (lf 2072801) (lf 2072801)) (lf 141304157569248)) (node (node (lf 5838921751) (lf 8412553066105004310580) (lf 5838921751) (lf 5838921751)) (node (lf 1024059) (lf 1026943868396666976) (lf 1024059) (lf 1024059)) (node (lf 108203214782563847118798886) (lf 1153009475872096282) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369)) (node (node (lf 516123) (lf 9371864823832450269238) (lf 516123) (lf 516123)) (node (lf 5973286983) (lf 1022399588717477908) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 1153049061915164752) (lf 16980517101) (lf 16980517101)) (lf 3383707)) (node (node (lf 11611234467) (lf 8412697184591615311930) (lf 11611234467) (lf 11611234467)) (node (lf 132506252353681) (lf 140752723427366) (lf 132506252353681) (lf 132506252353681)) (lf 8389599349) (lf 123154228576334))))) (node (node (node (node (node (lf 90119) (lf 8926462030) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 9371927876426256826426) (lf 12550758563) (lf 12550758563)) (node (lf 1080987069898621072) (lf 1022435874480783408) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1024117)) (node (node (lf 10403045515) (lf 9297969755648862617644) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025317) (lf 1035947767908483150) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620443) (lf 8559964868217642598414) (lf 8523620443) (lf 8523620443)) (lf 3178761)) (node (node (lf 963853893275631750) (lf 918833285265195060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389042221) (lf 9371981940512506298464) (lf 8389042221) (lf 8389042221)) (node (lf 8781695141208057757862) (lf 1153025968546758682) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473749)) (node (node (lf 1318945) (lf 100063611830326) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1022418280415428628) (lf 5973352521) (lf 5973352521)) (lf 15906676909) (lf 819749699107340332))) (node (node (node (lf 1597579) (lf 1008926172358901850) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 1135009369001230394) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287650886516756) (lf 1044959920871243838) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 17114783975)) (node (node (lf 1171471) (lf 7896125292435443646508) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1135039055815114830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1040471) (lf 1153018271159943182) (lf 1040471) (lf 1040471)) (lf 3227925)) (node (node (lf 10805780631) (lf 9298122882434240004148) (lf 10805780631) (lf 10805780631)) (node (lf 516153) (lf 9298240003512342544486) (lf 516153) (lf 516153)) (node (lf 66528037642313) (lf 1153022670414479392) (lf 66528037642313) (lf 66528037642313)) (lf 3490145)) (node (node (lf 88255274378863047984037892) (lf 8855446061760190873654) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 1022435872735952918) (lf 6107553867) (lf 6107553867)) (lf 1974385) (lf 1035926879402246196))) (node (node (node (lf 581639) (lf 1035953267547095140) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 8412697194487219961932) (lf 1450033) (lf 1450033)) (node (lf 6510288983) (lf 1044959922616074328) (lf 6510288983) (lf 6510288983)) (lf 1007675)) (node (node (lf 11879456911) (lf 981879284820557868) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 9298194958719975735382) (lf 1515577) (lf 1515577)) (node (lf 123709622460577) (lf 1153022669609173012) (lf 123709622460577) (lf 123709622460577)) (lf 3211569)) (node (node (lf 14698373275) (lf 1026919679140855860) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 1022408384273760268) (lf 14161633475) (lf 14161633475)) (node (lf 811083) (lf 7969876235535350530084) (lf 811083) (lf 811083)) (lf 3441009)) (node (node (lf 12282290339) (lf 7896125300132025040954) (lf 12282290339) (lf 12282290339)) (node (lf 14027432139) (lf 1022413883174158368) (lf 14027432139) (lf 14027432139)) (lf 132506789224625) (lf 1135007170716205110))) (node (node (node (lf 1384581) (lf 138546787581957) (lf 1384581) (lf 1384581)) (node (lf 12282405043) (lf 9371981929517390020684) (lf 12282405043) (lf 12282405043)) (node (lf 14698569931) (lf 6789140486433576091660) (lf 14698569931) (lf 14698569931)) (lf 1153061709118619838)) (node (node (lf 12013723795) (lf 819754093462863924) (lf 12013723795) (lf 12013723795)) (node (lf 4228341787) (lf 8855473103149164445786) (lf 4228341787) (lf 4228341787)) (node (lf 107598678076771388835266596) (lf 1153018271696814102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293509)) (node (node (lf 270363) (lf 8264979114614571089974) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 1022408384407977998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 7969876246530466807864) (lf 7584194661) (lf 7584194661)) (lf 3539321)) (node (node (lf 12416524455) (lf 1135009369000886330) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 1022435873675477028) (lf 62127843434573) (lf 62127843434573)) (lf 2007219) (lf 1144016568994218042)))) (node (node (node (node (lf 548875) (lf 139646433083399) (lf 548875) (lf 548875)) (node (lf 3288703013) (lf 1008908579166224442) (lf 3288703013) (lf 3288703013)) (node (lf 745555) (lf 1022421581366280248) (lf 745555) (lf 745555)) (lf 16980549861)) (node (node (lf 7453250302387237781643) (lf 8412535047308448284716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476296319140) (lf 1144034160575987790) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 794711) (lf 1153006176531857422) (lf 794711) (lf 794711)) (lf 3293449)) (node (node (lf 1253401) (lf 9298077846437966217268) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 1144037459111116896) (lf 516155) (lf 516155)) (node (lf 62129454243941) (lf 6789149504627947126816) (lf 62129454243941) (lf 62129454243941)) (lf 3342681)) (node (node (lf 15100813457) (lf 8412679167994082541622) (lf 15100813457) (lf 15100813457)) (node (lf 14027399367) (lf 1022431474555158548) (lf 14027399367) (lf 14027399367)) (lf 7584211047) (lf 94567060324396))) (node (node (node (lf 7158066364012550996100) (lf 119855693889626) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637135) (lf 981896874993238092) (lf 11879637135) (lf 11879637135)) (node (lf 48934106488855) (lf 1022435875822960708) (lf 48934106488855) (lf 48934106488855)) (lf 16577781943)) (node (node (lf 1140973581) (lf 9371864818334892130348) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091735) (lf 1144052852273938510) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288977) (lf 1153030365788028942) (lf 6510288977) (lf 6510288977)) (lf 3211543)) (node (node (lf 12416393365) (lf 8486484157588052852788) (lf 12416393365) (lf 12416393365)) (node (lf 4228325409) (lf 9372081023002843512934) (lf 4228325409) (lf 4228325409)) (node (lf 132506789404901) (lf 7674728328156437577760) (lf 132506789404901) (lf 132506789404901)) (lf 3424613)) (node (node (lf 99517413531813) (lf 8855464076158700388406) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504387) (lf 1022407285701640218) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510992432) (lf 1144013270325116980))) (node (node (node (lf 1630343) (lf 125352379449351) (lf 1630343) (lf 1630343)) (node (lf 11216124826914660876304) (lf 9371927886321861476428) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120901657) (lf 140753059471464) (lf 8120901657) (lf 8120901657)) (lf 2056379)) (node (node (lf 14026940557) (lf 8855446056262632734764) (lf 14026940557) (lf 14026940557)) (node (lf 8120639543) (lf 1144031961552978006) (lf 8120639543) (lf 8120639543)) (node (lf 1859683) (lf 6493947550754970746902) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 1319067) (lf 1035926878395613236) (lf 1319067) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 1022421578413490188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 7231952435987167510576) (lf 1958125) (lf 1958125)) (lf 3359091)) (node (node (lf 1384489) (lf 8486421110491804434490) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1022425977802244128) (lf 114912724033677) (lf 114912724033677)) (lf 8892402629997261095088) (lf 963872583764852794))) (node (node (node (lf 1646737) (lf 139646903238776) (lf 1646737) (lf 1646737)) (node (lf 12550856883) (lf 1135019264605880396) (lf 12550856883) (lf 12550856883)) (node (lf 15101288653) (lf 1153022669072302092) (lf 15101288653) (lf 15101288653)) (lf 141304359002337)) (node (node (lf 7748434236364146507923) (lf 9297978767246163886132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 9298239996915272777818) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 134705543946405) (lf 1153035863883120662) (lf 134705543946405) (lf 134705543946405)) (lf 3293511)) (node (node (lf 270351) (lf 9371783759039157452854) (lf 270351) (lf 270351)) (node (lf 1035937878814244998) (lf 1022424877082640398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501029) (lf 1153040264211398712) (lf 8389501029) (lf 8389501029)) (lf 3391869)) (node (node (lf 15637749925) (lf 8412679170193105797178) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 1022418281623388198) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056419) (lf 1026932874152804428)))) (node (node (node (node (lf 1138821) (lf 1026938369496236039) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 8855464078357723643962) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 972878681226281016) (lf 14698569923) (lf 14698569923)) (lf 8121147495)) (node (node (lf 81000834017446539126980612) (lf 7896044227642150830124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098979476296204436) (lf 1135030259721961550) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6107619407) (lf 7010483402019495477262) (lf 6107619407) (lf 6107619407)) (lf 3244301)) (node (node (lf 5972893719) (lf 1026919677798498356) (lf 5972893719) (lf 5972893719)) (node (lf 1040447) (lf 9298194966416557129828) (lf 1040447) (lf 1040447)) (node (lf 66528037642343) (lf 7010555469509138186272) (lf 66528037642343) (lf 66528037642343)) (lf 3473755)) (node (node (lf 2886000675) (lf 8265123229802647207990) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 1022405086409916438) (lf 14564270277) (lf 14564270277)) (lf 7449927759) (lf 1080958476085460999))) (node (node (node (lf 565253) (lf 1144034161180262490) (lf 565253) (lf 565253)) (node (lf 12819161231) (lf 1144026463994495052) (lf 12819161231) (lf 12819161231)) (node (lf 135804116066455) (lf 972886377807675462) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466164312)) (node (node (lf 2214731789) (lf 1144008871808450604) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 9298140915524447191126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401054597152) (lf 5903633724897170210836) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227941)) (node (node (lf 14564139161) (lf 9371927873127721943092) (lf 14564139161) (lf 14564139161)) (node (lf 3825606689) (lf 1144052852273938552) (lf 3825606689) (lf 3825606689)) (node (lf 1080992019110461608) (lf 1153035864554209312) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 9371981917422762115126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 1022421579353014298) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363537) (lf 100064484245558))) (node (node (node (lf 598057) (lf 1080990363332509798) (lf 598057) (lf 598057)) (node (lf 16174686377) (lf 9371954907919625748556) (lf 16174686377) (lf 16174686377)) (node (lf 123159866687688) (lf 6789068428839538032652) (lf 123159866687688) (lf 123159866687688)) (lf 17249050861)) (node (node (lf 1204243) (lf 1026915281094344748) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 1008926171352268890) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892579) (lf 1153006177068728342) (lf 1892579) (lf 1892579)) (lf 3440955)) (node (node (lf 10805747853) (lf 9372026952319524274228) (lf 10805747853) (lf 10805747853)) (node (lf 918844288368394372) (lf 1022435872064864268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 1153029268558086192) (lf 1958115) (lf 1958115)) (lf 3506547)) (node (node (lf 7046766631) (lf 9371864826031473524794) (lf 7046766631) (lf 7046766631)) (node (lf 5436465223) (lf 140752723378208) (lf 5436465223) (lf 5436465223)) (lf 974965) (lf 1080966174076698682))) (node (node (node (lf 7379454317793767374980) (lf 6862999537914772619308) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 1008923970718318670) (lf 12550824083) (lf 12550824083)) (node (lf 1794253) (lf 5903624714399380570126) (lf 1794253) (lf 1794253)) (lf 141304291885280)) (node (node (lf 12147957909) (lf 7896044232040197341236) (lf 12147957909) (lf 12147957909)) (node (lf 9224227823600260169882) (lf 9372081016405773746266) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074083391570215076) (lf 6789122479731647971354) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357)) (node (node (lf 221207) (lf 8265060179407863906358) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 1044959917650018318) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 1153035867104346182) (lf 8389500973) (lf 8389500973)) (lf 3506557)) (node (node (lf 1400875) (lf 9298122885732774887482) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 1022431475763118118) (lf 132506252353741) (lf 132506252353741)) (lf 1728691) (lf 117656804573262)))) (node (node (node (node (lf 1335431) (lf 117656804851798) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 9371981919621785370682) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973254165) (lf 140752723574840) (lf 5973254165) (lf 5973254165)) (lf 8523800631)) (node (node (lf 11610988683) (lf 8486340038001930223660) (lf 11610988683) (lf 11610988683)) (node (lf 31339772698647) (lf 1144039658134208590) (lf 31339772698647) (lf 31339772698647)) (node (lf 745551) (lf 1153009475066789902) (lf 745551) (lf 745551)) (lf 3162383)) (node (node (lf 3825475609) (lf 1135006070466002996) (lf 3825475609) (lf 3825475609)) (node (lf 140200551866551) (lf 9372026978707803340900) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454227529) (lf 7010591498306157215776) (lf 62129454227529) (lf 62129454227529)) (lf 3277151)) (node (node (lf 8338730055520019054755) (lf 981884782378696758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 1022421579084578838) (lf 15638143177) (lf 15638143177)) (lf 1974511) (lf 1144008872412823596))) (node (node (node (lf 1613957) (lf 123154228772960) (lf 1613957) (lf 1613957)) (node (lf 1071953479747289230) (lf 963882478497087564) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076770979996205891734) (lf 1022435876628267088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496542763149099064)) (node (node (lf 5436088337) (lf 9298122878036193493036) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 9371954913417183887446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821457) (lf 6789140490831622602772) (lf 17248821457) (lf 17248821457)) (lf 3211559)) (node (node (lf 12550627475) (lf 9298167918430513791028) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 1022399588180606988) (lf 13624713411) (lf 13624713411)) (node (lf 1080992018976014504) (lf 1153018272636338212) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457387)) (node (node (lf 10846928731713944436742) (lf 1135007169977974838) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12249124497688531386380) (lf 1022435873004388378) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303419347153) (lf 1026920779524898870))) (node (node (node (lf 1384583) (lf 1144040757645852679) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 9298185946023162839116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1008925627905540248) (lf 5903651734897633214476) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304358953151)) (node (node (lf 3422773267) (lf 9372026947921477763116) (lf 3422773267) (lf 3422773267)) (node (lf 833265998702641304) (lf 8855464095949909688410) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 64328477483045) (lf 7969714098252183502870) (lf 64328477483045) (lf 64328477483045)) (lf 3522881)) (node (node (lf 87971266199692) (lf 7527109351664846848054) (lf 87971266199692) (lf 87971266199692)) (node (lf 1026932878649892996) (lf 1022399588314824718) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859755) (lf 1153040263674527792) (lf 1859755) (lf 1859755)) (lf 3424633)) (node (node (lf 7046832169) (lf 1026922976333381690) (lf 7046832169) (lf 7046832169)) (node (lf 5302181903) (lf 1022418281489170468) (lf 5302181903) (lf 5302181903)) (lf 2023669) (lf 1135009369739460666))) (node (node (node (lf 2885787659) (lf 8264952087519248678956) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 1135024762163740750) (lf 31339638464533) (lf 31339638464533)) (node (lf 2072781) (lf 6493929531958414721038) (lf 2072781) (lf 2072781)) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 8486340042399976734772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389091373) (lf 9298185957018279116896) (lf 8389091373) (lf 8389091373)) (node (lf 128108608413863) (lf 1153018271965249562) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)) (node (node (lf 4228046863) (lf 963870381587415094) (lf 4228046863) (lf 4228046863)) (node (lf 7047028807) (lf 1022401787740766228) (lf 7047028807) (lf 7047028807)) (node (lf 16175177933) (lf 1153049062452035672) (lf 16175177933) (lf 16175177933)) (lf 3408255)) (node (node (lf 12550774955) (lf 8486484160886587736122) (lf 12550774955) (lf 12550774955)) (node (lf 1080987069898653896) (lf 1022418282294476848) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8121131109) (lf 123154362794062))))) (node (node (node (node (node (lf 155655) (lf 9060679758) (lf 155655) (lf 155655)) (node (lf 12550758539) (lf 8412724206189379584058) (lf 12550758539) (lf 12550758539)) (node (lf 8855446076609772716176) (lf 1044959919931719728) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 958565)) (node (node (lf 13624270987) (lf 9371756731943835041836) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 1080983764853276750) (lf 134702591025301) (lf 134702591025301)) (node (lf 794715) (lf 1153003977508569102) (lf 794715) (lf 794715)) (lf 3211529)) (node (node (lf 7896026202252887867526) (lf 7896125296833490157620) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1423205655862738988) (lf 9298240000213807661152) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 9076843046387410583718) (lf 1153035864151556122) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490133)) (node (node (lf 794657) (lf 1135007169977630774) (lf 794657) (lf 794657)) (node (lf 7047094345) (lf 1022421578950361108) (lf 7047094345) (lf 7047094345)) (lf 16980484269) (lf 837764097616855084))) (node (node (node (lf 1335443) (lf 1026940570734198874) (lf 1335443) (lf 1335443)) (node (lf 11879669927) (lf 1144016568390189114) (lf 11879669927) (lf 11879669927)) (node (lf 1761367) (lf 140752723623998) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 9961593089371192508422) (lf 8043699245025388494892) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730989123407757334) (lf 1144046255204073550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1040463) (lf 1153022669206519822) (lf 1040463) (lf 1040463)) (lf 3277077)) (node (node (lf 12416393367) (lf 9371909858729212428340) (lf 12416393367) (lf 12416393367)) (node (lf 516145) (lf 9372026979807314968678) (lf 516145) (lf 516145)) (node (lf 66528037642281) (lf 7674701306558673305632) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 88255274414891845003001860) (lf 9298167919530025418806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 1044959918186889238) (lf 13758980291) (lf 13758980291)) (lf 62129856913457) (lf 98964972961844))) (node (node (node (lf 1171591) (lf 1035953267681312868) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 8855419052257054507084) (lf 7583703085) (lf 7583703085)) (node (lf 8120901719) (lf 140751984681048) (lf 8120901719) (lf 8120901719)) (lf 2072827)) (node (node (lf 14026940559) (lf 9298140892434703007788) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 1080981566367072342) (lf 3825655861) (lf 3825655861)) (node (lf 141302345441441) (lf 1153035863748902932) (lf 141302345441441) (lf 141302345441441)) (lf 3309873)) (node (node (lf 981886983751221386) (lf 9298185932829023305780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 1022413881831981068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 1153018272770555942) (lf 811051) (lf 811051)) (lf 3457393)) (node (node (lf 15503515811) (lf 8043699252721969889338) (lf 15503515811) (lf 15503515811)) (node (lf 13758980293) (lf 1022418281220735008) (lf 13758980293) (lf 13758980293)) (lf 141303419117745) (lf 1144014369836744758))) (node (node (node (lf 1646725) (lf 138547391594616) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 1080976068808933452) (lf 12550840499) (lf 12550840499)) (node (lf 14698569883) (lf 1153011673955860492) (lf 14698569883) (lf 14698569883)) (lf 1153061709118554302)) (node (node (lf 14161207443) (lf 7896026217641687826484) (lf 14161207443) (lf 14161207443)) (node (lf 3959775259) (lf 9298194960918998990938) (lf 3959775259) (lf 3959775259)) (node (lf 134705812644037) (lf 1153022669743390742) (lf 134705812644037) (lf 134705812644037)) (lf 3342661)) (node (node (lf 2214780943) (lf 8412553067204515938358) (lf 2214780943) (lf 2214780943)) (node (lf 127008023060679) (lf 1022413881966198798) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 1153029269094957112) (lf 8389533805) (lf 8389533805)) (lf 3187075)) (node (node (lf 15637749927) (lf 1144016568389845050) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192783) (lf 1044959919126413348) (lf 62128917192783) (lf 62128917192783)) (lf 2023651) (lf 112159246368844)))) (node (node (node (node (lf 286739) (lf 139647037456462) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 9298167921729048674362) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 1022424879901212728) (lf 14698602707) (lf 14698602707)) (lf 16980549813)) (node (node (lf 1155085) (lf 9297978762848117375020) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319124) (lf 1026943867054456910) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8523620431) (lf 6125039686479826386958) (lf 8523620431) (lf 8523620431)) (lf 3326217)) (node (node (lf 1677910037) (lf 9371864822732938641460) (lf 1677910037) (lf 1677910037)) (node (lf 8523341883) (lf 9372081019704308629600) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 8560036935707285307424) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 123156108083344) (lf 8855401025763917086774) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270279) (lf 1022435872601735188) (lf 14564270279) (lf 14564270279)) (lf 8523751535) (lf 981879285692973100))) (node (node (node (lf 106501) (lf 119855828107354) (lf 106501) (lf 106501)) (node (lf 12819243151) (lf 1008918473160114252) (lf 12819243151) (lf 12819243151)) (node (lf 5839052823) (lf 1044959921273897028) (lf 5839052823) (lf 5839052823)) (lf 16577650871)) (node (node (lf 2214731791) (lf 981879282807193644) (lf 2214731791) (lf 2214731791)) (node (lf 135802505339063) (lf 8265123247394833252438) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288929) (lf 1153035863346249742) (lf 6510288929) (lf 6510288929)) (lf 3326231)) (node (node (lf 14563877013) (lf 8855419039062914973748) (lf 14563877013) (lf 14563877013)) (node (lf 466993) (lf 1135039055815180400) (lf 466993) (lf 466993)) (node (lf 132506789404873) (lf 1153029267484344352) (lf 132506789404873) (lf 132506789404873)) (lf 3457381)) (node (node (lf 125906229502117) (lf 9298185933928534933558) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504331) (lf 1022408385213284378) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510795824) (lf 1144013270459334708))) (node (node (node (lf 204817) (lf 125353386246244) (lf 204817) (lf 204817)) (node (lf 11879686313) (lf 8412724216084984234060) (lf 11879686313) (lf 11879686313)) (node (lf 103972048137830297584074776) (lf 5903597691702104670220) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072701)) (node (node (lf 11879587985) (lf 1008900882584829996) (lf 11879587985) (lf 11879587985)) (node (lf 8120639541) (lf 9372081014206750490710) (lf 8120639541) (lf 8120639541)) (node (lf 827491) (lf 6789095455934860443670) (lf 827491) (lf 827491)) (lf 3178809)) (node (node (lf 10403094669) (lf 9371981916323250487348) (lf 10403094669) (lf 10403094669)) (node (lf 125907571876035) (lf 1022424876948422668) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941731) (lf 1153022671488221232) (lf 1941731) (lf 1941731)) (lf 3391859)) (node (node (lf 2751782949) (lf 8855355991966666555450) (lf 2751782949) (lf 2751782949)) (node (lf 14027432077) (lf 1022431475360464928) (lf 14027432077) (lf 14027432077)) (lf 9445818464107209818288) (lf 963872583899070522))) (node (node (node (lf 1384601) (lf 139647037456504) (lf 1384601) (lf 1384601)) (node (lf 12282388643) (lf 1144026463994839116) (lf 12282388643) (lf 12282388643)) (node (lf 16980386011) (lf 7969876222341210996748) (lf 16980386011) (lf 16980386011)) (lf 141304358904033)) (node (node (lf 1220629) (lf 9371765743541136310324) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 9372026973210245202010) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041039229124) (lf 1153040261929697302) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663)) (node (node (lf 516129) (lf 918834384776822838) (lf 516129) (lf 516129)) (node (lf 8486466154191170060422) (lf 1022425976594284558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 1153035866567475262) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 12416589993) (lf 8486466146488078221370) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461298454544) (lf 1022421580158320678) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2056403) (lf 1080976069681348684)))) (node (node (node (node (lf 1204357) (lf 1026938371845161046) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1026922977675739194) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1022435875017654328) (lf 14698569875) (lf 14698569875)) (lf 8121147479)) (node (node (lf 9887797121270128132100) (lf 8043618180232095678508) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1499191) (lf 1144037459110920270) (lf 1499191) (lf 1499191)) (node (lf 8523571287) (lf 7674566188674247294990) (lf 8523571287) (lf 8523571287)) (lf 3260685)) (node (node (lf 2214797333) (lf 1035926877187457076) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 9371981942711529554020) (lf 4228341815) (lf 4228341815)) (node (lf 62129454243913) (lf 7674638256163890004000) (lf 62129454243913) (lf 62129454243913)) (lf 3490139)) (node (node (lf 11208532131) (lf 8412697182392592056374) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1022407285433204758) (lf 15638012101) (lf 15638012101)) (lf 8523735119) (lf 94566926450732))) (node (node (node (lf 1155205) (lf 1026943867054456839) (lf 1155205) (lf 1155205)) (node (lf 16040583311) (lf 8043744298613848326220) (lf 16040583311) (lf 16040583311)) (node (lf 1108004270019068102) (lf 1022435875957178438) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 13872496543863466164280)) (node (node (lf 3288473613) (lf 8265105209906579554348) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 9371927891819419615318) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272273) (lf 6789077440436839301140) (lf 15101272273) (lf 15101272273)) (lf 3260709)) (node (node (lf 1269787) (lf 8412724202890844700724) (lf 1269787) (lf 1269787)) (node (lf 1441185969377509408) (lf 124807724097604) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8855486620552901755048) (lf 8560262115688654241824) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260777)) (node (node (lf 8412526040113556504708) (lf 1080963974181027894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 1022424877887946778) (lf 59928551661581) (lf 59928551661581)) (lf 132507191877809) (lf 100064618463286))) (node (node (node (lf 79791760605869320014184452) (lf 1135033558995271782) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686353) (lf 8486529206778466173004) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 7231790286609372577804) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153060609606975724)) (node (node (lf 1543675923) (lf 9298185928430976794668) (lf 1543675923) (lf 1543675923)) (node (lf 833265998702641304) (lf 9298167939321234718810) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859779) (lf 6493974572352735019030) (lf 1859779) (lf 1859779)) (lf 3522875)) (node (node (lf 1319061) (lf 1135006070466347060) (lf 1319061) (lf 1319061)) (node (lf 8412634141899923931268) (lf 1044959917515800588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958091) (lf 1153030368069730352) (lf 1958091) (lf 1958091)) (lf 3252619)) (node (node (lf 3825541157) (lf 963872580610670650) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 140754333990944) (lf 44535523106831) (lf 44535523106831)) (lf 974931) (lf 1080966174210916410))) (node (node (node (lf 1138699) (lf 7527082324569524437036) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 1035945568885194830) (lf 1482805) (lf 1482805)) (node (lf 2072795) (lf 1153002877996924942) (lf 2072795) (lf 2072795)) (lf 1157564759124345056)) (node (node (lf 810731505810817156) (lf 8043618184630142189620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 483381) (lf 8486529217773582450784) (lf 483381) (lf 483381)) (node (lf 57731273252903) (lf 7010483408616565243930) (lf 57731273252903) (lf 57731273252903)) (lf 3490125)) (node (node (lf 4228079631) (lf 8412634131997808754742) (lf 4228079631) (lf 4228079631)) (node (lf 4899528773) (lf 140752723230734) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 1153040265150922822) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 10994520700901422022666) (lf 9371909862027747311674) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 132505178579089) (lf 1022435873809694758) (lf 132505178579089) (lf 132505178579089)) (lf 9224480056518695862450) (lf 119855693643854)))) (node (node (node (node (lf 1597575) (lf 1135024762768031830) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1080966173204283450) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531287650886631492) (lf 140749837393976) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 7986798679)) (node (node (lf 11611021453) (lf 9297996777246626889772) (lf 11611021453) (lf 11611021453)) (node (lf 65424767508519) (lf 1135033558256894030) (lf 65424767508519) (lf 65424767508519)) (node (lf 1040475) (lf 1153011674090078222) (lf 1040475) (lf 1040475)) (lf 3244303)) (node (node (lf 5972959257) (lf 1144013269854961716) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 1135032458745413732) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 7674674284960909033504) (lf 62129454227497) (lf 62129454227497)) (lf 3318163)) (node (node (lf 1351717) (lf 9298140897932261146678) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1022424877619511318) (lf 1663051) (lf 1663051)) (lf 17114718439) (lf 819754097153851444))) (node (node (node (lf 122887) (lf 1135030260460388448) (lf 122887) (lf 122887)) (node (lf 1071961176731369614) (lf 9298122895628379537484) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1108004270018969750) (lf 1044959922079203408) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1024123)) (node (node (lf 5436219409) (lf 8265123224305089069100) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1026938370838528086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101206689) (lf 1153018271562596372) (lf 15101206689) (lf 15101206689)) (lf 3309863)) (node (node (lf 14698111123) (lf 9371954894725486215220) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 1022401787203895308) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 7231952429390097743908) (lf 893003) (lf 893003)) (lf 3285391)) (node (node (lf 10847144904496058220550) (lf 1144014369366933558) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 140754333941786) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507057660081) (lf 1080963975053443126))) (node (node (node (lf 1646727) (lf 1144040758250029158) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 9371972922318135263308) (lf 1466419) (lf 1466419)) (node (lf 123159866572952) (lf 7674566187574735667212) (lf 123159866572952) (lf 123159866572952)) (lf 141304358887615)) (node (node (lf 10134659219) (lf 1144008871808794668) (lf 10134659219) (lf 10134659219)) (node (lf 101717040758936) (lf 1026940569861783642) (lf 101717040758936) (lf 101717040758936)) (node (lf 57731139018789) (lf 8560009908611962896406) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 2214813719) (lf 837769591484006454) (lf 2214813719) (lf 2214813719)) (node (lf 1630279) (lf 1022401787338113038) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 1153049059767681072) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 7046897705) (lf 1035930175722340410) (lf 7046897705) (lf 7046897705)) (node (lf 100949364581849158054887438) (lf 1022421580024102948) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2056437) (lf 1144016568389681157))) (node (node (node (lf 9597722763) (lf 8486313016404165951532) (lf 9597722763) (lf 9597722763)) (node (lf 3557072917) (lf 1144031961552699470) (lf 3557072917) (lf 3557072917)) (node (lf 138553499271372) (lf 6789077437138304417806) (lf 138553499271372) (lf 138553499271372)) (lf 3514795)) (node (node (lf 118207768879251) (lf 837768494790950964) (lf 118207768879251) (lf 118207768879251)) (node (lf 434221) (lf 9371972933313251541088) (lf 434221) (lf 434221)) (node (lf 135805189808295) (lf 7969822186842263846938) (lf 135805189808295) (lf 135805189808295)) (lf 3375445)) (node (node (lf 188431) (lf 981884780365332534) (lf 188431) (lf 188431)) (node (lf 5436416069) (lf 1022405086275698708) (lf 5436416069) (lf 5436416069)) (lf 16175177901) (lf 3441023)) (node (node (lf 11611234443) (lf 8855419042361449857082) (lf 11611234443) (lf 11611234443)) (node (lf 1008921229187940496) (lf 1022421580829409328) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 991349) (lf 126452897726542))))))
set_option maxRecDepth 524288 in
private def p24548 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc35b46978e7e1a5a393c73f0e6d1b863ab86e08d4b1d5c35247078e4e1c1a37bc7270ded152e3a4854a8e731d243a3472d8ebe1d72381c75f0e051b9e3af872c8db71b6c373470d8db61c3237ec6db0df91bbe36d86ee8e3f1c7c39c46d98e3e1b62363c71f0d8d1afe38f86be8d731c7c35c41f78ece07da35dc7670d75176e3aa85da8d871d4c2ed46c18e9a176a0fbc6c103ed1a3e36181f680af1a3c02b468d8d1a015a343c68700ad1a1634280569c870d2c2b78607077e023c111819f09c90ba632282e888c7190c23144e3899e138a272c4cf09c938d60268e349c67011c7194e198c9238626f7c0471bdd380e26a8e0285b7193416d4dfb83f237ea392c6490e49379e3248de68e7b168c39e4dd18c9237426d8c0391b6136b60268dac88b3012422c4dab8c9a36aa6d1c1e11b4536960f38da48397012c0e5436f809a0dba1b9c04d06e50db6026836c86d701341b54371809a0dc2332c6490cc9198e32486628ccf192433346618c921982334c6490cd135fe3248d7e836700ec0d942f58c9a0bd2235c64b08d5067626c819c868f135c1a3450989aa1422082c0490209041e024810682170124085410980920422054c0470151028e01b80a281ef00e407b41038092040a278c4d309e113ce26984f28a0f1354283450589aa1412281c4d50a05140626a8500836300ec0d841b9807606e20dac03b036906de01d81b686af00f41ab4355807a0d521adc03d06b50d6601e835886bb00f41ae42ed8c9a0bb2177c64d05dd0bc632682f085e7193417944f589a613d232bc6470cad38de0238e369c5300ec7144e238afe388a633c211041a319a720c1871a3538fe02b80f10d461a1a6afcd5f1aba18cc6a74e3d86de135c1a185f69c77157410382050bee38e62088413005902362ae855b011a373271bc0c71c6538d61a0836c9c67021c0544e3184020c6c11f4e2f808e012c11e4e2d809a10e2715ca9509362b5a714c05d003a06d2713c3130f0938960c38bd48df31d2437c4e23806e00ec12981f9043d388613082c70545387e2ac85ce9c3b073c5fc4e179c2e015a70dc0571c2e026270cc59b0cc5380e2cc85028e5f1d2439746898eae1a2402b43ef87de380c02b4e0580ae38140d147698e5a1d7c3b846ab8ece1aaa3a7c76f0e9e176a351c7690d45385e34986869c2b38542408483090a29fa70ace15152e125455e4e15892e126c53a4aaf950212845574e13956e12245464e118916123c5394e0f87f601d2366c75f0d991d463af87510bb51a763b3869c9c1b0c8c11d4dfd9c1a37f455a4e0d892e128454546938ed21a4a705c0d100e9382618082fb11f520a61a4841e904f20a441380749c0f015c0d28e058d661a1a701c6890eae1bea35ac7570d693806428885300e937fe09a80749bfb126c53e4dfb84a637e62ce823e9bef03440c78071080937d613a82730755376632485a31bb123fe067818e8dbf034c03a46d78dbe1b5a39ac7490e691de63bc82fb11fd37ce069840700e609726f8c36109f137be06280a89bdb14d46f5c1ef05c137a61cb80748d171a2c02b473d8c9a0c7c33344fd89fa14e22a5c73d0a95379e2cd86609ba3189c330476d8c9a17d413982751ba211aa33ec67d0ed937961f285ae9bc708042b14de1826e377e3268201063e168c33485eb05e937763268201063e168c17685eb0cd137061008db98b120284110470f8ef61c3a392c59b0ccd19fe33f872492470c7c33a445981c6042a22ac45500e211623bcc7791246128c48d47798c9a3704498840f0ef2155c0a2846a8ef336e44ac86270d07193418f86688cb71c3c34187410b5d10fe31782c2887310fc2f484388ca3190432887790c37190430d85930cb5376e33586629bb30c7c3314dd78642198a39dc6830e76152a6c1c4d30bca09b46c1800d03ce13c26eac57f04a6087238bc67f0e2d1c463b787109ba70ebc6e8c3ad00590eae1d583a700590d16045834501d600b26e7c2470b59373626b84d900591bd63a486f49b9716b43b6876f0e85372620b87409b8f16246d04dc58c82196a6e1c2470b5d36ce100823e8ef336cc3bc4dc1893a246a6dfc0a1044536f62b38dbb8c7e19426dcc4a7123536de20784409b6b1c3c6d9c77b0ed536c606f80f68d171cfc3454daf84e217dc07382be9b5b0cec1b64295807607840cb81b485170a2c2f282949b57099c1764d818c5a36026d4c5eb0bea10da6d3c039025a01d26d2c4fd0722365a6d1c197036534c66d085630c96051a696c1e303c20872695cd2b06f20ddc6964d2b9a620dfc6954da18c9a07f42b14d9583f236526cbc04b1b2d367e02581e500e936762d183229b3707e42c48d998752158a6cbc1cb00560dba6cac5a10479364e026839100e9364669d85a91a69363e0a482929b1b170c16f80710a751ace3b486b2801b078400646e98262063a006c04b032e072a000c00d000a00041b1c05706c61a143b386e89b17191c2c0860d0cad100e1cd807487fb0ff40368402882b10542354d8984ce0a4a37fc70f081a0d2c34186ff083d13be26984ee8dbb18bc2fb46818d021b726c3c13b05d11b4e3b786d29b0b0e5c29d42db83fa0bc216cc2db00de0b626c1c26d04e6072a20bc77b0ef1105620a84170059360626a85a1039214226bfc6290cd114d6034806f04b914ce29980730a69) (q (ReplayFast.packedGroup 6 0x158a3b6c5f50ed9081e2b08205040e10527b3c61d1b893d963358f4a9ec715ec75e45d38eb218e22e8c5d30a9a17427b0c57d07ea17223aac4d10ea93d7e6dd8e5f0c6906960ec81a49cc7164426885151cc53d7609381089eb71ccc3b54f598ee61ce42d5476d88d60ebc3b64f57862637127aac1dd016e024412686930d893d4e79b86349ea318dc39687449e9f18ac2804f4d84da0bb26e7c56b1b9d3d2e2cd8dd09e93152c3614f478e5e1c527a2c6f7077d1cc627083b90def1bdc3984f43872e0d72360c2610d813d061a483b89e7f19243148f3d84ca17da793cf270f011d0e0d7858504391cae39587429df73bec3bf4f3b8a36138c79b86369e73146c2704f378e561d6a79ac0d1031d3cb613580f3051d3c9e39c85ac9d3b161474e4dc99b9216aa6bdc0e701ca17da699c273040a0bca377c4f7037d1b6e09381e505620b72363c5790a711abe30884f48d1b1bbc357451d8b3e19a228bc68d0d8e09320d2c0430066064428b81bf0d761ac4342851d0349116636d869a86c735ec7228e6b0b4a12ac22c8363030e34cc69a8d91095a34e4796853a9a6739143a48d7b030e0d8c2d28d3300d2031c0848e409a6712ac202436388b235ec1b181871a6a3644256839d1a710d8e1ba807300e2116412582491af60e641c6839309221d2416f8f27066a34e46998d2f1e6a04840228339006a0d8a793cf271a493cd669c84291a653cce0398ee29c83390464e4f3181a6101a796c06f08ad39060bf8ce088b335ec7228e410cce061c64e817902fe33ec670874908b1199e2d1822f0ccd39066bd8e409bef04cc0c74d7b9bee39ac2558f310e9205346bd818f024a3cb42568d0902ea33ba796cd0702ea33b26bdc5a500da01ac067853b1d1a35ec79685a9065e35aa798ce451d1f12ac22a4e0782663a3c7034d7b9af612b46be4f2f8a6a063a796cd5d095a356a795c5891d653ca6038818e9c0f04cc22e4df7895616946fb45178066145c2868e069e4f12bc6b64dcb8ace372a792c37d0d113c8e31685a10392140a790c5510ac2087278fc11b01ae10b407e4f01896e117a060c0c11e0103a607485f689d313a40da4f1d81e200240484f1b856a17da78cc6b90d313c5e27583589e2b0f2c1aa4f1380f2029a788c07f018202a2787c5f30bce0b02786c1fd1cae099c139822104463c2e0f481b49b97372c6dd4f0985263c1e0f581b29e0b033c3744de9807a37a21f7c385096602f41f74f0389d60d72480c90105f2221244fc2ff05ee227a780c07f01453bfe207843a9dfb107c380875a958b27bc17d8ac49df71cb431b4ef991320c0c5074ef78606225277ac6c10eb13bce1c28c3e9de304b41494eef986e2fdc27b8c449ddb0ab40844eeb80d601a41704ee9855a3b9e09382de8c1717fc30589589dcb38e421d4ee380e20b7a3afc38b0ebd3b860c881a29dbf085c0d9487586060bec18088749db7390c57c4ec783fa3b6c7634edd8c9a09b436e4edb8bca0bca76cc40b0d813b361368ecc9daf04940844ed581e21a8c3564ed38c1e099c32b855305e53b461008daa9d9f15bc7574ecd86360bba765c3a3077d3b2609b82f29d8f161c32b4ec584da0c6c7294ec381c60412760c1fd05d9273e4f083e3139d3afe13087509d7b183c32b47498c52168c3a44ebb8c2a1d4275cc1f904413ade0fc823e9d6b18442fb4eb383f2158a758c0b501311a0e2d186829d5f0d2c2724ead835e0a4a755c2671ced3aa63028dba9d4f0b3431c4e4f8c22393a71dce3b05e53a9626a862b0bed3a8e30884ee9d4301fc0164e9f8246040a74ec1af09e13a6e0a882f29d33099c1774e9780e601bc22f4e958bf6375a749c12902113a46099845f1d1f01b40c74e8d82620b7a745c67f0ec53a2603484069d0f099c1474e858c4e19a2741c12502053a060d7858509e939fe29f8dba9cfb0b1431c4e7b8816107a73cc2670bed39de10082f29ceb1df4739c67d1b7539c62b686031b7539be0fe8daa9cdb06ac10e4e6b8c4a167c3304e698b421402733c7070ee939962b784450c0e102c1a5841f07721bd438249a59a6a34cc1eb8c9c9307260c23889a49307260c24e899a9b7f18146eb49a59b7e26926b8c3e3069635c2731c7550c6a1ccc3ac43538b060d4c2774e618e2e176a725c5811c95397e33e875a9cbb04d422f4e5b83e614da72cc5fd0a1e18da72bc1fd05e5395634686bf0379394e10082ec9ca3143c3b3c56f0ecd393e0d7828c9c9b0d2c222840b0c0e107a725c60d09dd39260428dee9c8f02140544e458b46374270dc5a30ccd37c62708ddb883e1c1c3984dd78ae636ea6dfc491130536360f880749b0f07c429b4d838052040a3bdc0e302051dbe2ff844b0c69104e21c84370826040a3b3c34b09c11d7e19d836e8ebb00bc70d475783d60b7220ac64b08291d5630f8df08ea707bc6c6474d8c8a361a3a4c6491bad1d1e0258d828e7f16246df47378c92376a270c4cf09c103c601880f089f3134427c41a5806606920d3c033034d068e01981a2869b00d41a64095805e025204bc02f012d02460178090812700bc0494099805e026207ec04101f9029e01f80a6837f010c0df41c1808607020dec0430379070e02181c286cb01141b244fb89a213ea380c76f0e011cae3b7872a8d831dec36047338ef61cca364c77b0d911b8e39f86e28d6f) (ReplayFast.packedGroup 6 0x7a4002828309a6135c1ad83b70cb70cc460743b7865208245cd84d509a6161c2f086571f62157441b822303d23e8c23e847708f600140a882830a26094c1db41898d2a06243444513866230621dbc03509a613544a2838306622d2c5d98c0d016a01ec115809117da1a5402181d50d12062457c8af70a2a2bea002c27709aa134c7d8818509ae0d6c2f985e1041205747c9828f04a6196c0028b4f07060ca45a6822b0a2602bc1178b38800b134c26b835b1f2600141db8329170d0ede774816b16f5001605a8137048a134c26b835b09aa045c00286950d261a94078800701ae0ca4370894507060edc53186868dc330847748b9e800b045c05a8137048a134c26b835b012201dc002800900f203c435383290dc2299c588c22f16d9299e26984d5128a0e0c1db868b14c714642938b108dc337bc5b5465b96ae30bc5c880b50cb602641da83fd187d196e08b86950d4a03c406b8329174e3ba4612451396762d1408b804303aa1a2c35380f10652035c5a68ee91679004604c86950d4a1b84078800700221d741a685230a26298a1dbc94509a613545898adf14b62c6420d858d0746118c1da83b70cb5251626a89450696299c530c50d14c5251628d850f0696298241bc4d509a6161c2f0865717363ec423e84d706b615747d485f302a602740ad8217052637547dc8fb7066220da4a1c4d309aa250241bc4d309aa30645ee883704fe25064a089450a2a250a7dcc5e10be60a4c7db833117093ede2f885f303de0b8402d81271f6b03b46e64dd59736085c2ae8dd49c3b3e6c617837f187d2f665ec8e1d17cd3ece13f8ee09f63170c2994b9b89a6161c23e84d706b611ec2ae8221043a054c0ad8b9a9f5f047c08b8b8e97370cc45cd833317052e6e5cd807300de07ac22f8c0f17ff107460b4b9b8be6134c26c85e1036a0a3c5ff83331762057c5cd4bff86660ca47748bfe9f5b15747d485f10be6134c26a84d90bc2012c69681cb052a373414782b101d93eae15881ca9f5300ec01b82229f4f02d47d2c07b01213e8e26984d91e153e86097845e92a302fc0588b70929b25444a64f9f84f609e45c04ef185b23bc416f4bd983b207545ec4f9d806a00cc5f04f9b870e0e0c6154e05832238127ccc0b5017a2d4a7cbc6890d0e1a5478ec6a31e393e561e8835a9f2700c401a8b889f2300c471f4f8f9b5e2dfa7c6c2830ebd3e2e61f84b31889145e2d4851697d72fac60381d117f12fae0ee81d517d53e267c38bd1095a2f3a7c3c4b1095e30f27c2cb8f09662e327c1c135071e117a7c0c5c51cb53dfe5c5842d16f53df6038807305c13dee02480e31b99254628689509ef30de43434f77859a23aa7bac4d309aa07cc29c807105c11d7e26984d90ebd2c067ba8af70a362c027bac50f0a2a2be27b9c4df17953dc6022804117413dbe0938f6d8bce17c426a84d706da10f27b5cc4d1ed331243198c1c9e370e7429c4ee78a92118a74ec4d309b207b40da4df18ade0d2c6f84db1986210746244daf979610745e84da584b6173a6cbc4d309ae0d625bccc49188612cc5ea4aaf853a2e52279c03909e529d61868bc8909b306419a8c06906f2f7426f8c0e902b03341ff47a9894e29d23afc1eb03691b6e32c8e15155d13fe5ea8c1d066a302227ec2530b9513ce07080811b9913b63358de689cf0e6c2e280d308090aee0a1813f00590a262c786131b890a1e3088e9c820f0e4427940278082009c64340e58b0a13ba013c04319460114656802701ca0ac465381070c220ad4658828907220e2c659828719550a263088043194601146568435195613cc659828789da327c20e828918ed041e0228cad020e0ad4658410784e631dc0228cad083a32ac1c5827318ee009c0228cad06760aec21a40e5804e011465680e5086232c4083828718ee13f4655833b086a184415dc4e7057632ca27ec28718ee011465680e5086210746584287820e011465680e5086232c40138043194609cc14482870c22327c6538435195613b465984f383ce13f2276c63309be213221ac33b06b1041e0228cad01ca10c465880270086328c1b38391071a0e2c0068cb3195e32ac64f84ad09be107463b827302ae1844265883681cb011465680e5196210d4038838b020e32ac06f841d18ed10d60728cb1008a32b40218ca31b4a32cc08580270052037c63b82bb0c220d6420e8caa8577009c0218ca30db6329c31987a9083a09f46558c9f09da0d62072c045195a04a40724027808a32b401382b5825210c4072c38f08b5009e21a8c9d024a010c6518045195a2de45bb82b5004e13fc6bd8102804f010c6518045195a2de45bb8e830052009c07281cb086601cc1b742b5886a32740928043194601146568b7916ee0adc15d82b5056236bc2198104886b010c6518045195a2de45bb875f086613cc21a82b7056232a41968ca6886b01146568b770ebe2de40218ca309fe35ec0858433886610d42fb475f8086328c3af82b5102a3b9c6534815866a0cb4652822b19511d7e0f181e5194a0cd465344f39962010c6518045195a2de45bb875f1956365c0068da5193e13cc65984df102a111c4264d979b2e0adc15d82b11b5e04126cbc07100de0dbc6cb834305763c6a176c1e5039509ce0918db0840b09cc10282ec8b07160c1a884f49e73162411145bf8bfa3ce22dbc5bf0b6e))) (q (ReplayFast.packedGroup 6 0x40962bf85ce9cdb07ec7364105824e0412811c1c90c5a3c8c15e850b058a18da810c56d0c06138a6e9c51b1e5509ae2fa826b1ba611aa795c6191e55407e01d80650072018c16f828aa03b3bc4146501b8402099c0e390198356067280bc2671cad40567938613065e403a809c57f202307f410e500f8a363bee77d8288886b15ec21a85dd0cad3c9e2c785650512146c7934fed83f215fc2b146098c12146c7f64f0b8b123ce478582209ea33d442d64e0f87f2383a7f6c2c90c3218da71dc64d1c75157e2af8fec9ceb159c73a4097839e025a7d6c54f1f590fbe08f83ee9c7b013471e4ff186f63fc273dc6051cf53d9e2c78f6681b7045406d43cd87260f32705c0491c15375608c8dd4812b02dc04a4eb589a63ad27d9c1cf1f651bbe0ea86ee9cb3185472c4ff7872a116a789c1ed1fed13a60f684e8855f048c1574ee1839e3b822dfc5650b7d0b962a782e48eab16543aa4eed815a3c4a76fc1e91dbd1cde0938eec886b166c39b4027807e009a1c5c38b086940361ca8d968a3b189428e4e818c223a02805c38d1c6936b61c58dac9b4700ec6d150098a5a19e27f6c0e90116051a7a6c31d1e9939d673a8f669beb09ac7f643ab875637d409e82f29e570b3431b4eb99e560f2410f458384a63ae20ffc611035e1cfc2c181ff03f600b413580f30525401e7e18500a00b0e7422f4dff83de37fa282c5a10a09400e1cd85c503e214f2800c74f0d960a8a7ffc385017e1a127fec39908b5036e21680db01f93fee02081150d113a8e0d88ea303651166039806d0b3a097202ac05500a2026422c834c9ff3031c7234f03872e3c0a7fbc4eb03693fd609086889fe715fc2e64ff1885212b42274fef803e0d521e6c03d019a0f3403a801f06ad3f6e0668fda880707c42014089811602242b14fed84d200b258cc33b16313fae2b983a30771382e0928e0a9cf3193473c4fe99cae36847f3c141027a37327f2c3a107713f8e22586390bae107a7f0c4d709aa17c42f384371fbf0e341b64241848229fc24e8ab68483128c24c8a8c847309042ac82388e7713442c6873a943b25b46c08a1c9cc7030c723461f8c3e111c7314fdd824e0ab4081470b8d161c2c2274fdb879a028a075c4c5031d03a607580e89faf01e47eb4fd980de01ac0c74fd7815a024a10ac2150ac53f561cc80749fa70e3c03a4fd18766024a7e7c5a507f93f361d983549c2f01ec05c8e171f813f2e01080a8844b12ec099845e8437086c2a982248d1b03f434683649f9304d416f4fc7872e0d627e2c135073a116a75ac2651d693f0e19d838b06a93f0605c83b501253efe03d80929f7b07cc03a4fbb8266030c0c74fb99af60412159c2b3057217da157c0df02090aa615782a90bed3ede0f68d929f3f18a43324f9183e60b82792c0451e493e3e00b801b00e93dee00a801900e90a1614282810bed3cc61bc83d507d93c763498f1c9e3301a4036845e9e2f07cc29c4f15872e3c5a6d2c57f1b493b0e0948ec2812f025c78c8ee09bab036413e80f0812b083c04a4daf80d201c4202857d07fd2ece0218e5497371afc0e04b87839e06440d344f183e607ac278440381a6100a58cc3931e292be6696822b057e072a57bc33106662ff253ac33106523032533c4af1889298e0428dcc909f2ef42598bba85cb1574172484b8092012c78746e1808e090a36cc4b3182d1a667cf8bdd04fe2e121dbc0af16e10b961118fa3044104062d48bce80232dfc08d8bd0800b161c2f086570aba134c26b820908fa11ec1ad800500220b945e5810102b608845a082b5179e171c1fe4101800a0b9400885870bc211ec23e865716fe0edc080827704fe09ec5e0875f178d0ede26984d706b62f2c2ae820902a608845a082b5179e171c79883991b5d0ad61da80b90131040600282e516fe134c2c385e108fa135c1ad8bcb0cae157426a8bab02ba036404e810117a614cc2e08fb1179e08745e2837f1f5a07b405f8bc30a72010c0e8839d17a2046c7c8410185ca057404e800509a6161c23e84d706b611ec2ae8fa90be217cc7c7810101da373402f805b08bd040622a85f309aa13642f0804902520ad46e6845f179a0404039839905be072c5e7828f17860f5427b8916860f07ac77442e58b0e178423d855d0be605640ab822304423e8c06786e9051d004600285870bc211ec23e855d1f52195c26984d50412193c34a86990d4a1b6417286e1044608840f48fb11f4600440a683b6802309dc37084d309ae0d6c2f984d50bc22f2c5a08bab17a60c1c0a8838316fe0a3c425808516c202b442780111b5e0ed409a845f07322f3a427c10f172a3ba453a484b909603c40878f7b1729212e06a80d71b9a01245ca46e182a605645d542e58d2a1a9400285870c9e1b840ac809d02b62dfc06c82e5178e20de13d811901e10b9609b855d1f520b943af8fb704390b965bf80d90d321b6434a86a50be617841048277052606b418380f105ca043c5e48ee917291b863708137000a161c23d855d04422d041dbcf05076d1b8609b858708f61574047822304423e8c1db82831e0a05721dbc5870aba08841118fa309aa134c2f086571f6217cc002847d09ae0d6c7d4828f1e5a055c5e38bcb17a60c945e484d309aa094c1178945011a211c4278515109500162c3855d106e088c5cd8fa30bc2195c23e847708f6) (q (ReplayFast.packedGroup 6 0x181418e891d0a8a374c795850b1b7a1dc4366846d13fa29a44fe859f1bc10c762b38cdc8497118c1258ddd20e611c44b142a784da0c74760424b88c6377430c82030ace18141258ea90ee21b34396891d0a8a3cac31c850b08860a9c184851d13de168c74242a78606225c44a889d0c4e103c2cf8503087606ec07c82a68497186410185670c0a361448e85451ba63cac2858dbb0ee21b3412589c5139a272c313859f0a3a140c143830903763884478424b840618142a2891d0b46228c10186050c323cac48e8dd30a8a18e422685270a4a080c30285671b761dc4366850b0b461ddc34087030ee61ce437c86f509560c0447e86250a0614040dd835f05460a9c2ec889304960ef419b424b8956092c2d385a90e3612a40bf83a107bd37864f489fd13f6189c28182870376388447b4d858ace181466ece730eb51c763138682877b1c742d785430b220ef405a8cdc8e3b02f41f28cdc8e371c7438d868b1ff6010c1534cdd89521c6c0b582a5054e176402188930d11326e3128682920b036407848fd94260a1c47e4893806200d421145458a2a185431b446388f2118a270c4d320e23a042c285a303f24122231c20309c2118c6f0889288c718142b38dbb0ed61c3c206904f08c60e942a248938606224a451c3090a3a19a431389ee9127127444945458606228a270c4e10a8a2414180849d11e529a6184851c920b04dc18f82da8a8b18142b38dbb0ed61c3c3b8840d209e118c2a283a5138618fc0fe8f4d12de3afc48244e18c0a159c6dd876b0e1e1dc439687730e5e19242d181f91166138409b901714d241cc4ae4a699ba626f624e89dc92bb2574447896689c3413c6ee90731396374c4ae4203840613844de86711669274e1f28fe4937b080c7a346f788463b2c077808f02b9138623c847b040626f42708a6919ba0bdc4e944e1840629c425e8cdd137a274c2388af50ce617fc17c88e10afe16740fc82531fe608843a1850b011e2c8c1a5856f09c21bdc76545db883e1c1c2ed4b1b965a1b5c3ad4a6d881e17da278c6111d020a1c0d78ead1c9e13c41cb821b013e369a534c95b0ce225524e9ca290ce2288a4dec2030b4a3d1a138c271005925e609d90448a0f18b4283491d8bfe410236bc5ff0dad16ae2c885aa911f0d2c2df4869869203bc21145ab87ca16aa395c5910a3615941a583e50b7e1cac2d5486583f236e23a6c2651d020a1c19f8e4f09e218b46c246d58daa118c2a287508e3304ec38bc51f209d1b5e26886152055188e28582868abf09a44e943eb888e1082101ccdd04060fac447451f8c8a1c4c38c87510dae151c17443eb8cda0bdc1f5847112650fae24e891c840719b466e83eb040611c42af8af0840741cc336820308e225e450143eb8cde19b466e874d0e2e2cbc83986490b4607e443588670a3e2c7c32289bd08e2098c578813b07d5147e0ff88b287d7219443484ab07d611e453643eb8696159430384cf081a0e8c23187150e261cbc37a87030ea213841dc841f0846188c28f838707d6046c385471799ba41cc3a6847903f2168c337866d0c9211c438b4a21993605fc66f49d383f640623a6c66f0cda19242d181f920e628942ff8a210fba1f6c4b5874d059a18640ff873f1432067c79d49b983f222cc2c481f909a63a040d78eb88e2f191445987168e9b1d34459c4d30b0a3a0482490708407080c17c846d118e1274459420388e20be4463813b0405223e336906f0cda25e238bc88f1372267c09d8716911f17fc1318619111e2bb45348b1b081a04ec82784cf1cc1223e38b813b14962974570474d944a28844b589d314ba28622afc49d1551080e10182f9111d080e20685ff061a191413182f90c3222ac82787130e321d4436b874c81d3157c07485630406051a4bcc49d13c91c5e38b8a4b15c229744cf47178bfe0c34322840d12f2411482789af0e321c5c13186190dae176c3a6c5470e9929762ff834b1ba63cdc2df497994ba41344bc50738b460c846bf504d899e1914131904ca0df11c4501433f9d020a1c75a833f20dd41c6740828720df0e5c1aa506d8052051a756c6111d59412e1a5904a9b3315f46cc506b88e22bd266eccdd0cde19c4834c47120cf2bd4832c49d15593afe30c8ebe9f23049c7c850638c56380a065c0cb014541860a7822299e733cc0ba8cd6a0bf15dc2a54cdd9bba3d1a64cccdd02fe326282ec0e31fb90cf619e83b098ff31fc66c817f192531fe0b5816d18fd416e67a817519b131d665a817f18e94166627817f18b537962c88de498fb05b463e505780d601a416f50558a2a16b2814d02912ae0b1c4de5029859a40a2829c2070eda0bca828cb2f1636143c5924b298a362ca2177c31f05dd1396303834b09ca413e206904e9e77159479d504f8746118a6a5cd4b06663472826c6191dea374a825c5650a3616fc39585ac9e8f11ec33944e59e8e1392824c33d0ac5411e0f782dea08b181c2b2851b081a0d2c1d184e11e8e118a7a0cf4109dd410e19e8354a083185c2238638a06f40dc4ac82c7137d40fe0268369005940f62868b2ca07707c412e50398a2a2c5a81bc2cf059a23ba81ac40d08c540ce069825ca0632bcc5558495159940be01280a88dc3012c370502d8eb640ae321840d0e9d40a616788eca04f0b7c148461f8bfe187a17ac2070eda0bd27b3c3131ecd) (ReplayFast.packedGroup 6 0x3a661cb8d969d1727e424f8a109ce716747f64e61887610e4208836c9c870bec17c88d09b9f19242d18de292e7283c4f5840b12e536160a28e989a07189c3324b038c92168c6cd499588ea361423e82fb132929a62858e0292e7193c4f5844712e60c0c44c4a51982a1c624cac99515ad293e29685cc934f111c4f7499b8a1e2c0a4cac49d152925e62ff8efd13dd2196129886492eb099c0fe8fe90e7e06ac1d5492d87260d723f9c9c9140e24b41a587f292e725744b2c9a705f625924aec5ff13de1d6c380867d083e0d24740892d05f616c42678afc925b283c7388a0691533a2c25a488b9152222c52e88ca924f24b44e440e9840619ec23e80e88e331c644f746098bfe23e450389650c120984267861920591c6627087588d830c7c72944e18c321b02074c20301d213846e78a508b63191413186191dea27ba270c5b10e32121c49382f9114e138417b8908924f16c433d8719090e2914493907312e5249e22585ff05f2186416689ef114e3cec3b28587033e1a040fc821d048a0cda444c26501ea0b5414748298b3e14023a6c587000a3aca390c19f01de0a4a38cca43081a41cc2ff897505f2413417b88a9149e138448540e9840616c433d80e90e32121c83987208e8b0e541ae47218b46112c32485ff133627bc3b0872f0dea0be44618587000a07e42b1839f1c862b7427082f7125d1c662d8867b15a61c6417c88cc8e330e8c2c381f902760bdc82789390e2a138439786f51db503a610185b101d21c6417c9073090e1c8c4608889059a20a238cc0e9040616c438c82f9117d1c6607482030b6241cc38c82f9111503a610180e920e61c82391c44b0bfe223c28d895d0e5e175c3b086348e43121c39084e110520b3c16688e88e430fa422587450bfe1c8c390872f0e5a223c4f7899681d3080c33d85870b621924074892712f22b44306874d0e9525e63958a80924f265452e8ad109c21d2e17b892881d3080c33d80050b0e16c4324874b12f218343a6862905c61924186813b05ee168c19080e907fa249c48949798c5200142c382e30c920c3409d82f7208a24dc30785a3064203a41fe8a8f124f0f94681474b8e96138438c82f711d522ce18582630c3204ec38bc40d0e2d1d2e38c897913451c6620685ff0616098c30c87188de704ec82745b19bba249c6ee8d8514d2361422588b31bba19ec2b483e91cc2225c12386f312c616c43a5867f0e8916c62d785b10b1a142c79189fc8de7112c2ff8619059a297431c89fb0e5a18342c086f29cc3121c6c24de1807a00ec27a4337830e0c4419b4dcf890e291a6d4c31f1da120a633d85810c1a112c41486f2939b189c21b495d8bfe0d2c6ed888e89c3192427048e3859e3dda459d07311651d160c384b48de70fa42b486f30e421d1425a83330b5e16c42a1850b1e8122ce6ee89271bba257433d85a30c9207e445988e30c1a161c4e68d859bba33764fc849d13b527360c3844b10521c8425a83e914d120a62ff87030e5a18f431c850b0bae20a4277495d924e27340c3895d14d3121c4ff495d889617fc1f484b50e461c84397872d12ba27be30c8ea6939b282c496c96514ba281a493c9c9090e271a471c2cf059a238a48ccf7d1cb921a602c802c87d7102c1f547f38ee21c0c20f420388e2080a125c1451d55080e10182fb04951f8e2968f228fbf134475d46af8a1e2992318c1af0d5e21a4756444d8e06181431f84cf0ece0d2c3a88631083d0c762968286849711e4125866f12321134125866f063a3b1450246f9824e37aa18ec203049619bc22686f70c0a15cc6dd876b0e1e0c74827444d849619bc2268203206e181418086f912b2240c4778935121e15fc0fe8619074615cc6dd87730ee21dac39786f50e5a1c3c721891d0c6e18e48278949124e142c22181371cae17946d48fc309dd1136101824b0cde18143f98a27140a27544b68573059a18646dd87730ee21bd4381872d1e5618e41c4844d0606142c2b9840d0fbe1f8c13b860511420a1c50d834b0a463b2c7f5842301723e5a48cca4d1147127451a47f384ce407c3268203049619bc18188a3149a1fcc456859d040215fc80b8fe9116604dc1cf8a5f206a23f66da8e709147080c133824b0cde18142b98dbb0ee61dac39786f50e1e39dc181901f0c9a04dc09e8141209e20d44648dcd0b3a08042bf8fed11660e7c7218ae2913b09ac44ac55b0bed09ae134826a910337d42fb477789be0d3239ac26705e51c6e1a58fe48df30c0418188868def12744f345d986961bda125c2030c9e092c339454b8742152a20cc635083216fa2d3c50b1e451426025804d0a1114962c690548497080c17d824a89f71274551424b849613ec23889ff093a278227dc24b040613ec2924527859a2472292c31f1da20c04181888089f7092c101831f08e239bc180892f093a2462125c24b08e23774500849d13c5118e0a29016863b04dc766424b8406118c18e824a8953065c16043bd8b1a145430a84fa863b11c418e82cd07790c762b3831d1d521dcc23882cd0e7212a418f851d20e62662254c58d0a2a373c8398888863b11c42b38ea90ee61ce439a82cf063a0c7c737851d12590c760fe85670b1a145430a84fb0b5a06ec12285a3063e08ea125c4630406092c6ee831d08da0f7e1818896863b3774236831d077b41cc4b1431d8c32)))) (q (q (ReplayFast.packedGroup 6 0x61c6b18d2920ae1ba24fcc29713f129568318ae6949f165c3a84a438b32293a2a5c5730a95109613f8424917b03ec45e4a2f81f62ad2508c5871d7927e616c82cd1ac5266e0fc859d04a608ea4cac59d047925ce22580fe92cb07e411e495d8aa2155c2e545038c56168428144198bfe10641448efb0efe142c396891d117a0a1c5604937894a2b222edc4cf0696176a3f9c0ef05151b562d08f4e8c87006c49b451f84c6190c09d851f0daa1fca49ec57f0b9519562cc86548f4717fc1a587a287d717fc1f5493780b603da489c1ef1b4d23e636b875b0a89106620c82888ba735ec08544e189c2174a32ac5790ca9222e1cd83fe907f163c73a47f39dce0ba23d1c51b1ea616fa3b6cdab0aa63af23a8c3a120bd1c462ff8e508a3f0c5c131813b0a3d1bc626a85331899197e2078edc8833146c26786130c8217fc3c0877f0e5e1cb420c87508cab14b42e545778ab20882297c57909dd050e0a183af08d50cfe2bf822085e31c4433e8e7f206909b621d8f83088103fe2bb847701fe09b447182f10cea0b6460e833f0de215dc4ca814509e214bc1fe8d6b0caa0c045298a9507ca2c1a32ac913121514be0fe82751a66192c2bf8fa90a5e0c0441f89391bc514be3d1876c84db1bc419f857704da13c60a28e5685e31bc419f81fd0aee051418f82f0867f15dc23b80ff067e23e2231c3231ac50cfe2bb80ff08ee24f2138c26f04e103fe2bb84770de215dc23180ff067e259430c8995145e17fc2788a0f1422375c189876b082e37142cb893689e303fc19f8965061619d416683231ac6415c3748d2906663544823812702d633a207fc33f01fe25cc17d8abb0816111c19f896512ba1bc207fc33f127e15dc378833f0c4e195433d865f0afe189c20781f904a6388c1108e2f043a027c0d681ab02a6056c3ef826b1c6624e411e80ed01fe00347c7852f06ce20a219fc57708ee1bc42bb8463148619d437885770c9626542ff8a2f1116115419f89f90fe60d2c5078abb161e0c3c22390151ae62c1c7a1857f11d635f42cc899a867f099419f8e4f1d020a1c2c290710c22378431682d305aa0d3c29d801f00ea096c278488b9486222c2bb864b0c5e103c75a8995145e1bc433a85ff14aa0d2c5408a8f05f62c3c80a8b06951f282c80a8a10950307e42bf859d04a623ac1108d5502b20ccc6974a5595fe129c5474a438aee11dc52187488fe726542ff82fb13d6102c22387f294871bc4503867a945f272417d8a52940f15fc19081f904a637ec788822093f3281c17d8afc93533d0c1ae83930b99194e2b78652927315841d683af1f5200b2489c93907ca244a49fcd031b3a374249bc2fb13b523460b28d249167129c517488b861a0c545084721a0ae3ccc1ff46558cca195433446f18de21c842bb824b11a11f7e207846a8e9700ec01c82928e43370c378c4770aed19562cd867a8ca70b141a585ff0dce1c0c7578767033e18cc14580ef0849182615280f9087515de54084e59116182475984e50aee2b6449f8a4313520b6432a88d30622098430c82cf0746103432185ff0ca604dc827871309321b343968ebf0fbe2af47108f2b18362c140dd850b20c619e2329c58703fa26542ff8ec705e619e4329872115fe3c34267834b0ade023c27086f1077d1d1e2cc88b28e4317ac0fe82530b3a08844598f110e8e08f232ac2ff127d15de759874b0c11139644589370bfe1824759860f15b227e432a857711a619e452184e48aef099c39044e584ce39dc2bb89a91082210c32689950bfe04dc0a8813d0282413c7438d891b9a1c4c0cf81eb0e5a139416f8f2b15fe01c428584ef2086378a521cec50c1127e67698d8b1d7a04dc57f857b208a2c22390d017026e1c8249bcda90c1124a620686430ee21dac3a8870f04be3b24827488b932a290c24e8a2e8e973aec39e46098e9627e424f86088c631614318474b8c12222c24f874a924f0d2c49b48b38a5a401c277474b85ee0c3c494860f0e96362c32b8ad10af6161c56988b3117d1d2e17b89290e9619642ff867905f222fc323859d04a623344dc8ad0919b15bc1a5857b0c8e1674129874d03f20e7c7908221033e023c7a28eae9167091c793488b8c12127c75c474b932a127c52146099d661824508874b1166195c307888a9167161c17c88d28e972b644ca8a550bfe1d2c45989a88e971d2c445c2f7127d1d2e33c857b15b2265452a85ff0c1e099417c88d302761c86206904f0e261c0c3188aff069615bc2728721084518267598ebb1b16222c2ee860f0e9627e42768a0b20e618223a5c60f119a1d2a475cf4306ba0e4c2e4474b932a17fc3a582f7121622cc47548cd9d761d22445ceb31d76362c4ca86570af6222c5059073124d222e75d86570af6161c3a489951b160be444588cc9d7719ac0744eb3932a11fa721c93d11f323e41808a0e9c5707bc7464dc39c863be24cac47d08ea26547158dc3132a0c04494849b122526566e18995127e0c045874dc39b86092c7594e8b8b2e3712534c40d059a184c32085ff205640043ad81bb14d23caa6e1c475132a370c745849f08fa3ae617d8ad69b872654508899508fa0bec587456b8ad6370a3d4c4a50f513ace4ca8ea79d4e2a06253849f15013a9e56c849d152d24f617d82f712792346753893d05fe2342753c301060621f26f1c59d1bc5) (q (ReplayFast.packedGroup 6 0x33c12e481f81c61dde04281468ecf0e6c7de4759893a277a1d2c24707491c0618a82888daf18747ab46cb8b9a17442bd86748c13073c70240c5872a00f402380c51bfd10966978d39083a32ea152c20301fd098e221841d04c509862ff829705b20b3407c82a50d9a098407f8c1f1836112c212871906021034514887110e62bd40a2905284c30a9436685ff052e0b6416680f90c32307c60d842504c20c0417f8a2911c211c457a840d20563afc38c86cb0e26110c2238acf0c1211e45384609a09e04dc72b82db0bd617d418486088d9b080c33a4425854a256c07c89030bfe0a5c16c82cd0c32109407f820308e2306c49a8303110e07f423c890f0d9324a46df4425854a256c560875b0cfa3a5448784750ece24d2152c2a508ee24d423d848701fd0a9623d80ff01f211dc1528a050906279a152c29705b211ec07f86cd0eee19e430c82cd04c22b043ad87610e5e109417f87590d92112c152840d09061b5c4bc83491c96402455042a588ee15ec13088c903fa094c11081870622054c0ac82a502ea33d2212c701089617fc2128477090e2b8a212c34b084a16c23bbc0ff15821d6c13083b30bfe0b3430c8d8b18360bfc815847713f2232457188cd15dd1b36366847d08ee29342418a348ecf120c48f474fa0421da4738474383f2094c3a1474d88f619e2378c4d30de11cae3268de28e2f0e0c3bb46d38c96366a332c64b1b31187e2bc8a428b63181c76745918c8e1d322c0c6070ecd10d633584348a03142c28785011659151e2ce82531371147e1cc83fe827f103409f44098c4a20a21a7c6611b3a1992173c07105cd0a8e1518e70863b16046f042e986960ba218bc06907fd0c2e28787111e6e1dba151c50f05450ba61f18fe485cf01a420042a39cbe1dba136c66f1e95098e1dc81f587c2132a09fc3170a3d03e609f826d0c8a098c30c85ff05ce187c39580ff090e2b043ad82f705f60be40fa8455059a0c2c3ac86c9054606ec152844b069e166c07c813f04c6186430f872b01fe2b0417d82f906160b343ac86c9117a0a9207cc57f01f109b6395845501fe0bec17b844b0c3e0b342ff829705b2249460a840b0b6103e6322855f01f2102c3a784cf091210bc61a84751f863a0454d40f981f21b4c410881f04da10240a182e9026e11a42c842e98e2e11aa136c6d30c8a1d3c2a3817505d107d655a8933118e102c18e874e827f0b3418582630c321cac07f8ac10eb21b2415181bb054a03e43ad86d30ec21cbc17c82fb05ee187c1a782e70bfe230c313859b0c92103c23a814304da110421d804d071e117c0318069026604bc47c88851156028c145815d033e04dc234813f1d9e0ba46e688d703ea15e42b148f9881e050c2cd81f904a602a411e48c3869e189c166830b04c6186439580ff15821d6436482a501f21d8439782f905f60bdc243844b0c3e0b9c2ff8933118e0c742d8840904da110421d838f08be03d4145819f035e2b84767886514950c7626784d115c20c74573472b8e5611c417c82fb05ee0b9c1a7831904063d2c30f82cd0bfe24cc4638ab50816111c2d884cf1836311c5708fc5050d1cae206830b0bfe186428f461f85ce0d3c272c66b0af6195c2ee84ec869f0c2c16682e3052e0d3c07f84e50c3d1c5e135893901e603b230fc67506462a022c8c13f05d237340fa8d3089cb11dc131861906160b341a780ff15821d6436482a50ec619fc243844b063211f452684e507c62a32272c16b09690d3e18c82f705f60be423d895b11c241ac173830b059a17fc18c861904c61914206834f1646133c81590010b621d6c0dd84471e563964567850b20c62cb21a7c5ff050e142c2968b1b1e550b9e2ff861904c60a5c27282e7069e03fc33d8ac10eb20bec32282e306c639ac592893f09a23b64564434f88e20bec18c820305ce13941a78591151639ac573861f1c8a2ad22c8c2fb059a098c2c8831904060b9c2728e6b093a2a7a2c8c5ff11f10d3e17d84e515da127455242e789ca0c64173834f01fe112c56087610ec60bec39c867f16662ab41f38475096a29c419983a58ad237921a7c47105cf139418c82e701fe121c1a742e789ca0c64173834f85f62bd2173c4e50ce60c2c16685ff063218641318645052e0bec2068b33155a0bdc17c8591074a11e44ad88e114e21c5c395856907ca0b9c5918f4920e23a0460d8c41069e415c20044e58632139423d80ff05ee0be452a8a6908ee0d8c20cc419118529a618c84e508f611dc17b82f901d2295633c847714a9139618c8461090e11ec2724a559192284449a49f995c629745264319933611ec18c454184a608f220cca11125d0c6617d8a8f0632186420c8dc50b2e150430d828904c62a2c6fe8a9f154a18ac534499b892603fa49bc2531fe51b3623d80fe88331dfc396841908f62b0407f441985f6127c52a877f0d9a0c6430c8263059a0be415282a313f206ec18c86590c32098c1718297064622f44cd8419126d27e632c82e3063227e433986cd04c6186416682a303760a9414b8323133622f24fcc297064627e252ac77f0e5a1b3418c861904c62a3c16682f90546231c0dd85ff05ee3cac499850b050e2b846e98e5914aa2bb2547ca8f15a311c407f44fd8afe167427e4a8f8cb212ac33a831905c60a5c1918a8e9583112c2ff89ee951f12ac14b82cd1503) (ReplayFast.packedGroup 6 0x29c2113c2e9010e183c4b982f10c22178411385cb0afe15f46d788e11b4629c440a845f069631bc6a9820f1a89089e06983ff044e19922dfc0870c1e122456745938c1e021c834458b893a2bd2280c50f0a362ccc59685990a0101f6178856d1ce21dcc37a871b05e20ba473887730c7e09dc1ec82fb00f9152e243849115190efe0438549077e275430782fb14e1152604382e911860ba41df849120e6270c07c896e877f3aac64d8087077e326c04388a2877f051452643a184061982043c2e9010e124c56841938696184c2c7851b0b7e412c394872f082e1d846e2832b0c6d01f637a872f0ada133c1a583a10a9616042d883bf03261524291807d03461ad43474087893e183c043808f894e2a2a043c4a709e2223c2c9858b05d2129c25285f905e216b404785e10bbe29cc5428a8703f236040e482531ce60da411e808710ca0ec2447c2e9092603fc18a84a70c2637143be867d1b7e1dfe23c8a2c811f129c24f860f1516023c253849f09e30c0c457408f85d2124c07f877f09e2163c23c84a7093e0bc4543808f14591dfe17484a7093e0c664bf831913b113c617482f10c2639bc18484f11b891b4e1a58dbf1cce39ea2d6c56d0a3639c42c786130ee61dc43b587390e5a105c2d6863706560a2228ec88f073f1da46df42fd8e721dfa177c5e30bba10da047c34b0ade15fc2f085df1ce6094c0fc839f1e4208840cf808f1e8a16c2174c2e909260bf2174c2fd05de0bc4369856d0a3a1dcc37a8aab05d2120c47e8a6e8a3b147436948fd88ea2bca414c6f5074220a452745498a9220a2278c77d0cfa39c217ec2fd093e23f217ec4f105fa23f2278c8fd09e2092c25389e291fb0bbc58688fd08e22bca47ec2ef119f127455542fd894e2a22177c4f1119e278c17e8a89028a179417748cf9266233c6ee8a0c919f0bf417886d30ada39c43b986f505d23774500847513a10bf627882fd126617742418683141913c617d86d285fb1b4c49984f105e224e447e813b0bc2177c81a8487073e39cc17e88ce927337744f1493389e21774494c66f1bcd1b4e278860f0da62cd42ee8de70cde2c2c2488aa8924b01b47944423881a0d2c211475b81ae043c76a46d38c1e1b4a278c4f10eb6249454444f189e2124c49284711525249625384f0919b111456548c785f628322d3cdbf0ee61cbc2d385808eb7127c27846d3894e2aa2278c4f10d93183c2ee85a3074e19822b2c0d30801147673882f089e3183c59a851d144e13c457986c914de159446b46c989e22bcc24384791619159609b8eaa89e311d41788a6f0696183c59a8b310aca36fc3b986f509e1176609d88d68a3b183c17d8b3489e3274c555446d881a1762178c61105e223342f2846d0606235480b84f1026e2b7c46b8a5b08f2121c57d446d85e2233430882fb142d0e9e101867a85e314744cd851d119a0bc430885e50bc217742d0850908da08043648dbf1d8a407c1798471028204f41d3849f060623021d3c5a12036127c0168a45074e371a364c51d093e1474236876b082e080430986c90b2e37141848daa8d9318441258a8288db0bc42d0851d119a18442f0846d0d9236fc18182fb1396127c36946c98c2617e42f287710ed61cb420b9023061237142cb849f08e22a0a236c51d0c261844492859708da1dac20b83151b8911b628e88cd0c22249424d82f10b4217846df8303118e1b4c23686c88a3b0bc43ad851d118703fc1018e6a8a3b230c308851d0922277228ec0f90c221d6c178851d0642247a492c9dd01f22602461c75b0bba1a0a3adc61112ee233446180ff13622b043ad867d1d52159c49448c38c22230a46bd04f1b6a36fa461c47115c6127454e477f865e16b2364c0f9132d134672f8dbe85e31dfc46b80ff0d920bc4101874885e31dfc17886111da21342364c2f10efe18443648ed111851b263bf88d701fe1774331c5a30406198a178c77f11ae03fc46686110bf2177417886c91186080c1a746c98c220c84268c93914350bc618d831f13622c5c26882cd0c32080c100824b0e6a2b8c09b82f10eb63cac2a2850b163a16747b086c914bd1dfe46b80ff119a18442fc89330612249418d824b093e2b6c4cb861b06060b343bf877d11821cb433e85451b7e2b744328a44924b0c244668611124a186c3be867d1b7e24e44e5849f08da27ea492c309093e2b6c492877d0cfa36fc23a8a569267235c07f83151272127c46686111da2284c4fd861b0efa19f46df846d13952496309861b1b8a165c54c48d791ae2494499849312ef184449c8ec5143524e617d88cc926717e4466844b11f2184424989288da727ec369889a92532c744d88ac10eb619f46df830314be219446c49258c22124c58b48d78c22177446b90730d0626ac07c875891af41cc2fc844b0c2a184446b87710e5a18e4166891f8922260246bc5f9119a112c47c8611119a0bec6df85e50d82231c46b830310ca226a47cc6150ace14547af48d7942a03e44d643bd8ace0ef47ad8dba919b18443078b1f119a03fc2488a9a919b184430788cd1646080c46b8749135d235e3078611163e233459182030bba03e46ec8a18919b18443078471093e2b82463c9cb01f225da461c9b101f2286a45ec659040522ae28a850d163d20a610583be8eb320a43ac89fc910b0e3c1b7482993be12442388a089043))) (q (q (ReplayFast.packedGroup 6 0x2c5c4288c3b09ee2fec15582b1045a309c5d4817d16ed2146269885310a2034c0f785e70be617b426a85e1071a38046ff8f6f1c79223e269885310a215542ad85f30a9e0bec7f48a1a90df217c287886e91033f9c179486189a613545918b2d0a1e2cd242ec5e70be60afc1158f0e90b33dcc5e0483b84a6087a41cd03d16451fce5f3820f16ad1dbe13e8be48e371fcc38d82030edd1fce33c87f2901b2e0c20e8c008fe7134c26a85330eea1c6a3d1cbe9183a09f45c9478189a61354036806b0a6d1dbe37884d50edd1dfe4268bd28eeb1354626876f8ed2146c2868b2a8ed3134c26a903916411d862f985e10522134c26a8c4d17d230745c9827d0da51d562f385f3045e08b415e475181be02320aac22102aa1cd657b8bc7065e2f12399c1e9036504065e9810117891ca660e833117a91c6e38d895509a62c7426a8b270a9e13ec28787290e9a3af238dc71b0e22001417f88dc8e37134c26a853309a62c7426a871b164d1ca633986f08e3b038c531471b89f6143c6264711840619da36ec39b0b011b4e4ac89490a1e253a2acc5530ab2172a364c59d1c611a3e1cc8e0f08bd1a0e07f83c08cff09c436e467d8ae617ec28a8f591bad198e65783dd1ae918d62fd88f88c4b1df4308c67d1b7d183e313840f0bf1115e02f805b08ad167e2cf86250a11164e02d805f08b50bf62fd85670b1e184c17e8325064e3d4217ec5fb0ace163c30982891df60bf43c0430b80763eda17ac6150615081e2c982f508e2081a2fcc049009a1102103c2070926129c5484207828a218443182070e6a17e476689828bf3098427d4595894e278217ac2f50b2711c4505849113c10bd618f859505ea05142c942f585ea1244251847115710bd617a848d14f10bd6238883910760bd22cac59513e2128c4f045958c4e27842ca84911415177e06f8e9e8b3301347e942f5828a0bd227dc4fb0b322cc22edc6070bb5164e3ef85571d0913ee2ef859309f62bac25584770cf5177e2c985a31ba212345634593878211c4575849f0b25175e23d83c08b27164c56383c108e2126457545938b26287c38e8b308b272cc41e085d7136e0c842c945d79662175c17d8b2e8baf0a5c1e0847115d60b8c336893f09322b1a2ccc4a71545164e31486590b25165632c86628b27198c59844f9871a0dba1e0c4f907822c2a2c1c07d0c96156c1d788808a7f192c44a846a889b01f4325840f0c4e22743ef43c1889a231a1ddc3c10a7e0eea2c0c4d509a614e22becdbf0ed216c2291c1ed0365133e0b28d00889b133c6ee8b0d1d5624ec2268522899f133c0a28ad48a9301f4149828f03d63a32226c4770899148e1808b0a89f311dc56a84cf893a2a4a25ac0810059113624f8ad486cf192c53642f18b4a19e2177c973161a111456642e980fa00ec01c829085473854709408780fa019401d803900c6409a03ec08709320bbc1b3847505d2021c223861705e2183c2fc807d089a1b4c51882a315a1113654f8a330a1e3d4c388407d85d2021c223861700fa0bc430785dd0a921e8c3698aa512520f621b3c2e9010e0d9c1ecc48d01fd0d9e177860f15160ba4043844705e20bbc369877e85df128c043c07d010e17746f3808707b20d9c03e82e90bba0bbc4c78dd901f227c2177c07d0bba376449f4087810e080c17882ef05d203fc73887710e5a01f42ee868315820ba407f836705f612444af4423892225fa177c367010e0ba4307820301fe0bbc2118491130d108e17480ff0c1e03e4210c49113c9107e4c980f913e90f662d2807d010e1b221dfc0430c110e7e3378e1886cf41cc03e42eb85d6081a177cddd00f9082e2bf858280fb01f4178836701ba0bc41b3820b0ed639c2151c6150545082e39982e9010e082c1df8a650c2a0bc41b3807d0bf20e7c5208e710ee21cb431a844305de0d7c27c859514690e7e3aa8a3486cf183c04382e90bf20bc403e820b14e2089c07f906b0c1e021c83242278b021cbc3b0844b0ede175c6f8420b88ea021c30785f905e20ba403e847901fe0d9c4b980ff0ada3aa43b987710e5e1c0c39690210ede18f40cf85d7058a1fcc21040dd873e160203ec0870bf209dc17882e9044e01f425a8593077e15b431f85230a42133c206834b1b7e235c3b987710e5e1bd438185b1089a3fac7658423083e224c06e80b900f6046c2be80f10d4e1a5c406809107b2082c3a845938a46143c290827714ca217442c857d869610342b68dbf11ae1dcc3b8872f0dea1c0c2268feb1d96108c20f80dd0172046c71f407d85e20ba428780870afa2a8411382f105d2143c04384b50afa01f4532457d8afa11c411384b5077e021c03e8a8c8afb12d41df82f1044e15b417485f9069603fc75487710e061cb43298fe2896b16642ce82e90a16164c2cc822705e239c43ba867f0bbe15f47b085c901fe25cc1f084b48bbf021c30786cc8b330bc4174851b010e16622dfce711cbe2b022c9c59305d2061c07f459385e20ba428d80870b26166623a8aef093a2a9a2c9c5930a16021c2cc82031ec1164e23a82f105d2143c0438ae9093a2a82113c60f0b2619d41134501945203e44e0422785d2021c307859301fe089c1b3caf509062ab2113c0870c1e2ab417480870c1e164c07f86110bba0bc4280838b0a362ccc285850f165a380c2cc85bf06ce089c2e4857d1ae2) (ReplayFast.packedGroup 6 0x1dfc3f282fb111e143442f84ff0eb11f9626984d510711dfe26984d5164e2c7428784fa8dbb1b743a686730db91da60f790328ec3313461884df17d11c6e42c8bd28dbb089c2698c4d18622fa426f87691639088e2ae854f06060bec36e87e5118e13cc11146dd8aba17cc2a782f3029e1d82305c80d180913fe2ae85f311010e5e26984d507363e02113c4d5024607cc2698ee30a7105564bd8a6f01f22752091c1230a9e178432b84d702aa1b743bf84d30e3617047e3812309fe1a0c00284d90a4615742f9847d0c16054417987f3072e056c1134397915a0be44ea42278c0e0d2c11383971802083446f460b8be6134c2f082930c163dd434c894912b2089c487477f8aaa153c38d85cd024613fc341894f0efe31144b98ec505f2289a3bfc39908be04d4099877e929f001426989548dbb055409180050e36134c39986dd0ce2170c341894f12ab237c46c85fd044e11f4456494f97ce134c4aa894f164206844ac494f8d06134c4a7894908960b3c62289191831253e0d0894e92ab2f9c2f985e10526084c0ad8b56929f17f4113847d121d24fe1ce86ae9267181c11346dd8a9e24cc09144ff8ce215542a784ff097e173a27fc5550a9e172c2e784ff0da707cc36e46af83e216020aac12302aa1b4c357486f830e1a0a369c0050e6615742f984d309aa17840a9815b05e60a4c36987f305fe21ba49cc54f1267178432b46af8246055438d854f0bc21abc2e386568d5f048c26984d70d5e11f41ad46af8ab6134c2a784d507a624cc3578a5e9267048c00281550e66134c26a83971d8a1fcc43784df1097084c5a747f38fe62362399c4d309b21cca0aac12302aa212c47ec4d5000a21bc26984d708fa1abc1ad834b180208445a7484b8a9e1554285871b0b9a055426984d509ae0f3c357815906b60d2c41dcc0106af0ccc5e54155824600142ae85f309a623640aa835702a60bcc3f9c2f91435055626981230e36142c2a785550b9619c40aa800509b206cc03781eb031e1cd21abc12304af001426988d904ae2f6c177c2111685095e00284d311b2084c1068b4682ab048c002871b0aaa134c2a784d509b201b403581b30a72055412b85cd019a0fec1fb80d105de236457f818710c10bbe26984d700da0d5c26c800500d606cc42c833305dd0e5e5f18b43076a2f8212bc2570e35055603684d509a601ac29c8123000a1c6c2aa854f10760e5c46c8155019e034c5e985c90ce21fcc57f41558aaa153c0aa483b80da1354269806b0a72048c002871b0aaa153c46f883b02ab17340aa8c06907701b426a84d300d614e4091871b0aaa153c06780d317a6172433887f307810e5e03684d509a601ac29c81230e3615542a78397019e034c5e985c90ce203fc3f9c06d09aa134c03585391e323e2a1cbc5fd00da1354269806b0a72048c002871b0aaa153c2e68c0707f60fdc0aa88ad044e234a0aac4d309b201ac06681b30fe5048e3668155024631320aac83b02aa1c6c26984d503e614e41cb839d10963ec40ad8850909707cc36e884a91f30bdc51448dd86020bec481484b8aaa153c42544f3806e15742f984f305e6231c04e80f31b990e5e26984d503e60e5a46dc5550ab617cc2a789030f5e3fa4443484b8d9a173a41dc4d909a60554762883b05a6212c0d9820b0e35212e76288691096231e17d8303114122765ab8be70426238417d88a0872f0e5c29c489589a6135c23c835a90d315742a7822290a336c45c9483b82aa1c6c2ae854f0ebe20ec428486196822f141078bc08f3b136426b806110d11d86111879d0f363f9a0aac1550ec21b3427f476182aa048c3b0871a90b7027411147618ec22f4c2e18bd48ec30cc460c85c3183905562f081550be61c6c3b0828d04a63b14428c8751097238417c8a288ec31c6c2aa854f0d9a173c3b084bf0bce15542ae85f3058204940c780c304791d862aa84d30a9e13542e785cb0736079c29c415582461c6c0aa8fa31d3a15542a7876082ab1c6c26984d902aa07a412981b282ab17cc2f0828f02461574269854f09b2212c0aa8522909730641978c068ec3172c33a884d17a610c62aa854f0b9613242e641ad807615742a78221035a033403a42ef97b6137c600425589aa135c218836e8247142c38d885105de048c2698b210a1609543668f6a84ab134c091871b0a160bbc42e812904aa1d8412b8e008ec315542a7839911b5095612a871a82471c6c44a825509aa2274595871b0a160bbc42d889510c2212c42e88c70aaa153c36685c90ec23da406981231fa9231e26a885b0aaa156c2f984d30a9e13640f481b305f63fa43ac489d85de225442e84d510b6212c285871b0aaa17cc2a785e1113a231c7d181e9051e048c70788db8d9a1722463c4d510c20bbc2f984d30bc20a3418086d291870bec513489d8a1e0f04177889510ba19d444e8187024a2f5244ec8ff1c49225644a871a90b7216c287886c8d5f1abc53748958a1621462a7855510a121be46f850f11b50bbe285854f0e36155417788518d9a172a177c8610d9a214426a886f0e36142c2a785550b92034c0f7855d09a60c0417d82ef0da60ab46d587590a1e289a429c3931b2d0bbe38d850b0a9e15542e485e70be217cc26984d50bc20c0436982d50e9601d47078399071a312421e82ee90a31c6c285854f0aaa1b342e484d309aa)) (q (ReplayFast.packedGroup 6 0xdd40868c2f0ea60e5c72d8da518560c2c0dd410d88623e6c1be80d30b3230a2005c0b91855000e6188003021a04740908bcb185a131c47f400384f2000c0df81d30086134c26c81f10e663b7c1048b4f005e1a1c34286930d7606f4005809083e3010c5f08f9d03223952001c003052e0a742ef8b9e837f134c26a8375186207c41ba8c2f1c3a10c406985c7098610120ddc3791851000e0018bcb058a0b4414d829d173e0a7c14c8b8917c209f40c885f30bc20a4408c8f9303a606ec0218b37099a09e41668c310a421a1c34486850c121acc37d86bb04120bb40df84f30ae230bc27b850d09ba30a412a838d071e30ac61684b307de24ec38583f10816080c41486c284ab135426b836f04aa109c61684af0e15148626984d506ea14440f88c2e8a230dd4218837d080709546144003858a0b4414d829d173e2e245f0827d032204647c981d30376010c067885b002e006c06a8125031e1ac407886a10d4e1aec35b81bf05da09e4001868b0806144461742d18be617841478fa285372e2408c8f9303a606ec0218be1032209f40de86bd0d761acc36782ed05a209e416586850a4230ba001c0cf04f20a6c00146b1859630bc3198c2d098e30c2165c4d309aa3ec461840039856074c02182d10d9e1b4435d81bd000606443458be11c3a0de401d81e91b2630a214dc0cf03a6010c14e82cb10b62e7c00b801b01aa037c5c48f9301e21a9c34583751b1a387213cc1d300a6013c3f98be103220cbc600880d04f22f2c35d8711037a2e7c14b829b059a216c0928c2101be038c47f8b89176e12ac08484271baa1aa4386844f185a08bc2628b6d016630aa13cc6b10fe62f8441c8b6d016630ac13c885890b70a5c14e8e83173d21664068bcb015630c426485c71e5d09e610482791dc120e611783251841203619680af162230823f9c7f3065e30023f9c2c50be6134c26c85e11dbe3e8c5a7828f066202e45e58c31185604ac26488fe8a6f05645a741f183e2170c29b47c9822e03c23d7c33518011dd671e8c288e9f084c770471183a60a740de4603815e02ec5b343058aba153c42d41238a1e143427d40f78eea057c0b08b5c813703dc188812301361b32091c1230c05026e1828005013613cc49c409b8e2203dc04d832518311c4609184d5136a134c40689b0860b048c26a89b509a626c407b809b060a203460c832b180d0c1607b8309024615542ae81e7047503de182812301ee180e3e387c90a9e178432b87af138113ce2e184f2860b1fcc09180f70f92134c04d85f309b2178418289c1000a148c1468710860b142c09184d5136a134c4d886030e9e067c18282450b8626ec2c68dca8fe7048c26a80f7136a134c4d887f3101b143c4df47f3824603dc40689c1000a026c60c812301ee1f242f985e10e220cbc3f9828c901b048c07b87c70f921ebe17d84ff12d90c16091809b0aba17cc2a785e1043a0a34448830511dd1eb626a84d903c6072a3cdc13311fd1e0641c8bc68eff09844ac4775972a05c45b047518072136426b808501c200b2279c7812075079e26a84d903ce072a174c5f309a613642f082e9051a0a3c76f875081ef026c26984f30eea006c02d8e290f5e03dc34c477589e61c4638880050eea1eb444382f909fe240a3bac2ff05ee1e6c27f88a08e231c44438895b05ee13fc514471186021dfa279c12309aa178404d85f3051a00342aa855d09a61364279805f00ba011c0d9823d000a094c6c388630ce61dd2279c09b0be6178414782e90aba153c40682f310b2193c46384f304160884796808d045e1c4461348598be6157440682f3024613542f0809b051a00342aa8859145200143998e0c90b3203404d85f30bc20a3c14682f910b2001439981570e69216604d85f305d217847968dcd02461354146800d051e15742a788e1013a0234110822f0bbe30345f7829d173920e65578bc2901b026c2f982e90bc20a3c0708dcd02461354146800d010a048c2aa855d1fce0c8c12147f38e66301a3f2c7e518651e763ce8bcc8137026c0918f331b2d0e263f98389070e30f23f9cef318891f9661f84f717e91e765e184f717a51b761d9835a88630e0c1c48c2c85db2f845c38bf085af135426c82ec844f135426b836c81371b7411381230aaa153c16b809b08611dfe3d6830305f6236a2a0cbe5083a2e0212bcb4f16aa107459d409b8a82048c2f984d309b2178416c8675000a3c2404d85410cea048c16c812d0506056c82388fd04ad150636e85410ce21b322a0c2d70dba089c09185550a9e10c62e59047025a214216bc6dd044e048c2aa854f026a10c416b81350aaa153c26190470b9910c609a812305be01cc22f42d7a08e172a04dc6dd044e048c2aa854f189a026c09a82df208e01cc2e682238986117a04dc12304463b8c04d42238dba089c03581ef180e0ccc5e984310dd1026e1138c2f188a1b7404d84d5024613640e5822704460b5c09687e485af06b416b42238aaa15740238540835b153c2ae8fa90aaa01d412d8ff3035a087204dc77f044e048c3f9812d05ae00e426c84d30366026c03a822310e5026e01c805909fe03cc3ce809b11391fce1138c45185e1f9620e8b908eff048c2f984d309b2178400281b31de11b7626c84d30dba07ac0d98005044e1dfc3398c4c8eff136426986dd03d606cc002803b09aa) (ReplayFast.packedGroup 6 0x3a82086c3991f4103ae26984d51601035606f8dcc818f1704299400b808e1d42003c4d509ae13e2001c0031712001c0018b8902a205945db400782ae2f2a001c0030016303c07781db03ae30041688be08007000c0058c0f0232001c5cf80d7029603c407580d7008230ac0058c0f023200c426a84d70d421a9c355868b06ea38741bc8c2906de109c07e8297053a079c5f84007800630ac0058c0f023200c402480c7021a1a9c0d6800716da00fc34386b3037a2f8413e8dd501e22edc06a800f0346212c0dfc4d909ae00dc25a41bd800630ac0d680c70016001c5b680ef0be61784147800b01de0b44600803f181e046401884d309b23a740db8c2f0412145a003c10d0d4e01240058c0f0232001c5f0803b0e3a2edc06c827b01e1001e08686a7037a30040018c2b035a031c024800b181e0464018827d1baa03c45db8007001e1c7434380370d662d3c10781a2837b01240058c0f023203bc1688be104fa37540788bb701aa1c740318755020506b60058c0f017e02cc600883916d9043600180eb000630ac063800b181e046401885550a9e1a2c0228043007e30a45f88b6d021a0e3c1c88c2d185e08b43198c010b9a16a427d410d8062000c61580c70016303c08c868b008a089c61440c786ea0e141bc84031859000e0058c0f00062f2c3d780031796002c607810d018e2db2086c32d045e3082063c0031796031c0b08bb68007002c60780d1035a000c5f887ad10ba0494086818e835b3004005832f181d052e005827b181d031e063814d1795031e005865a810315bc398400b8102002c41d401380f20242005c0811802031c009800b0d26052c5a78211016e06b2086c4c918610206063800b0d46134c26c810d169e00dc0408edf17c209fc0a58bcb022e03c406a80d71b9a01245cf410d8026002c34981bf037a2db403c810d012106f60df81c300260e5c61780c700161a8c02381bd010a2f840ec824d1796045c07880d501ae37345cf80630a22040c116829703e22fc2126c5f30bc204c46c78dea837f004c06980c7015a391c5b641ad812201e47fc8b6c821b08240d640c7838606fc5e5800b0d262edc0868b4f018e300409880d900261a8c078811b049a30b2063c0b7018e3e92126c4c511fd06fe5db810d169e004c00586931f4e08240638c01035b07bc069825d0b8e30c2086cbb7021a06b460081bf01b2002c35180f1038709dc13f875f17c106fe0988013019a00dc00586b30236043c6168b9f0732367c7058bf103d62f841068fb2835b004c01b80d900161a8c0f781ad01e2046c0878c2d173e0e6470541ad89b2134c76f827f17c104365e58bb71e2206b2009c013180204341ab41ad82c22db2086c0131802002c07586930a6e031c7d2814d176d031e26984d90412083c7838be08027002c359801317e203ac34980c716da06b45a7807901220824399810d17c106b626c84d31dbe2f8400586a304fe054c0ac8bb7179603643e440c780262fc407581bd018e06b45e5811717c2073c1178c2103e20a5c1508b9f024e411a0dec04703de002c34984d309b200ec3af81b31dbe09dc1048b4f1e3a3e940878bb70e3a2e7a0d6c00b0d66004c5f88be102b22d3c086c2131f6503ae61580b9017a2d3c0ac8bca818f0dd4086401385ae0aac61082b1173e004c600822d037d004e16b82ab064e3082005c5550aba002c16b82b1055609545cf8c21047e05a40b98bcb1cc62eda005cbf103862e7c08782cb0062010c0638687015606b4009800b1855004e05f80bd180238ac5e5400b80162d3c0e180c7173e2fc435e86eb01d60e641c6839b185a30a4617842d0dde13dc009836481d700dc5f881c3173e043c165803100861ab4063868701de179c2f885f30bda13542f080eb185a3db471e8c291e3e0a846108279180202ec0588bcb16da011c03f814b1f6903ae5f881c3173e043c165803100861ab40638687053204d406b810f01fa0a846108279180202ec0758bca818f135426b8375021a1b4c617837d06da30a2005cbf103862e7c08782cb008600c42f385f30bda13542f080c7001601c409a8131185a2f2c05a868706f63db43ba40c780da02ac343810d018e034414d410d89a6135414f400b97e2070c5cf810f0596010c018800b180202dc34383750d8a134c26a816b1796063c108824d0b4a30c472d84c91c39002e0e18b9f001605fc5b6400b83862e7c00582791841002e5f881c3173e043c16581ad00861af401882a1037a06440b98be1176e00ec0868ff900161a1a0e1c2ed03863002176c127035a2fc402180310aaa157426a84d7048a074411e810300420bb4185806d0186031c1b68bcb185630a408b8f788617049c0d6855d0aaa091411e8fcb02050bb605580a8853f3c5c70e41c3824e411c0d6cbf100861af401885e70aaa134c2a784d9052e0a7c02482ad024e19a461882ed185e14440ea81c309ee30a40de819117c200ec3af81eb036600143398675035a383c1c78c2b0b9a30b476f811b169e02e434342ed8aaa30c42ae84d309aa3ec411d42cb83a2075460082cb185d0a7e14b86ad173e043c06b829901f90a6e5b6816717950a6621384d509ae10ac2178c2d110a30a213cc17f162109560f784d509b2072c11582b1045a30845cf81bf82fa2db20ddc04303aa1a1a086c4d909a607ac0d9855509aa))))) (q (q (q (ReplayFast.packedGroup 6 0x40be8095023e0b140eb80a70386024c34380570d261bf47df81a5171605445dc41a590a6076c7c68d97053e0544036807307e20f5c5d68b5f0b4a16a45d8825d045a08240d28bae83b72e345be83f107ae16a45ad8e491705024e0be8095023e0b140e180570dfa024a0ebc00310a60e24005810102fa025408f84d309ae00c434380570d261a8c37e80091f2a024e001885316a63cc45a84009812a3ac4049800905fe03c2000c17d012a047c162800310a600f426984d71b2e0d6c02f83d11f32070c34380570d261bf41f68c3316a63efc5dd80931fae00045b8842d0e3a2e8a0e1c031006600bc11f8b3a82fb05f41268f7081bf3e547cc40bf8006134c1c580950006214c61f80bd023e0e2426984d7187201140538b57005e1a1c3498d9706b601b41d980931fae01dc0548b74814f09f4001400b8006134c26b80a7001602fc7ca8b56817f000c053800b012a214c26984d706b60f445aa8b53169618cc25984790781029e2f3855d0be6134c2a784d509b2073405f81dd03be07640ea8bfd17ba2fb40da81b305a2012c11680a715f102fe0e684d309aa136460c81db03a6075c6038bf917ce012c0e5822d036a0b4442e80a782a20ba2005c0a7012a037c00188530712002c6228c3f1832025405a802f0006134c26b8d9706b60e2c0368073076630e402282990eba1bec426820907e2169412e400b8006214c0058c13014e025405a802f01be0e240e18c11008a3c9437d84d309ae365c1ad806d00e60ecc3ae83f10412091c2d2825d17f9002e0538095016a00bc06f800309a6135c05f8227171e0d6c1c583b3186e3c9434a800a853f2e340a88bba844f18cc1e08895000502fe053809501be000c4298389038602fc3198895078102fe05f8c36814f025406f800310a60e242698f8b044e3e140538c17017e0e2c61b40bf83be025405a802f000601147928695005e1a1c35184d309b2135c6cb835b00e60ecc049875d0012082407881b30edd029e04a800310a63e2c05a802f0bce037c01e85f109aa12cc609863303be029c0808c331e4a1a54222829f1b2e2dc402f80730e3a02fc21e87e5158504060e18002814f02540018853016a213c053807b005e134c26b8f250d2a0402113c095016a00bc06f800310a6134c26b835b07160ecc0a8884f00f6024c34a82271e4a30dc2598c32844f089c0ef86d884f307cc6f4400b81263f5c03d8b7300162ef211fcb431f1a2d2a113c1df03b2304c7c68be281ab012406a41f1817602d45a341e79d560c8a0bec04500862fca091c1e70005045645e867281bf047c067c11d182d031605e83b6817f179c2f984d509b2072c11a82be814b171c33d409789aa250c0be81230a36252a04ac095019e000c26081f0812b029400184d309ae2d847e3885317a6089c5e081d90066011c01e84d509b22f3c1c380c5201a2f4404b8bc5047e02fc04a86b51ff62e5406f8dcd00fe218408a81e51f5504565e18ee104ee09ca04ac00b17561a5426984d71f2a0d6c5a083b300f6025204bcbcf012e02e45a0807f1bdd025e1138bc1045a2f0c0c880c5201a2f440058bd3179e0e1c0ec8033008e00f426c84d7012e2d0403f802d01be2e5408a8bb3052e0a745e3812d208d025e5e1804317562f4c5e783871782076401984d309ae01ec04b86870d2604067e8835a812f2eac03d8bc3201a2f4408a8b9503ce0ecc13982770426025a062cbd3179e0e1c5bf827d168202e408082790232046c5e380c517a109e61138bc1045a2f0c0c8804317a60764019803d09a6135c343869304f22eac36e8fbe84f308b45e180470e3a2e545d9821f854208bc5e44101979e09f45a080b916fe2f4c1c38227178207640198047007a15542ae854f02021734430821f0f2a09e438e8b95021e134c26b86dd0eb909e63ca8b4116fe2eac7d286950d12046c13c427d89ae134c7ca4279a01a2f4211fcbc717a618cc11f422797a6089c5e381df10a62f3c1c384d309b2135c8068bd1024218cc11f8edf0e662d04104835b071602e41d98bcd008a1d7211fc5550a9e04042e684fa844f2f4c4298bcf09a6136426b81eb0ebe3e340d9827716fe40345e8811b1f2a00c410483870aba153c5a0822101723c740dd822d1785033e05280cf17a9068e0f98da6819f000c5bb8895019d05f626a894d1285033e0618f291b2d029600184d5014a36b46cb83930345029600184d3014a089c1c58bcc814f134c1c58c32814b000c053827902ae3a644298c3f06fa0d7c2aa80a50aba033c611827d047e090c3d682b102fa2e8a11fc0a50aaa157411f427d9846304c13e832b180509f66098b8d187e17cc26984d50bc20b445f1829104fa245c48a850f1235033e5c685f309aa1784165822b0fca033c60982d117c60a4413e8916819f033c26984d706b611e437442cb806230fc01f80a5180625440ee900d187a046c3448695053f134c26b835b07660f447eb8b52853704940c7425589a6135412a429986f63fd213cc853179d09562e28d86849b0ac416b40a78006089c05984d309ae0d6c1d983d1168201e404980a70d21089e00184d309ae0d6c23c81f1924a365a0f3c4d309ae0d6a053c69d014d070e269838a837f384436d41bd837a10a42158ba0837b30dc2178ba4835b012407181be83470f6c1ee8c3281d703ac1e0414b808e) (q (ReplayFast.packedGroup 6 0x14c0a581630029005e3138efe802b168c00b801502d21f640a38dd110361234341846f035905a63a485a31ba205a400b8015028e11c41ec414b80a6052c0be81890fb20f04722881b034a06b617d8866834b11bc24c882c831305f43a4806300ce03fc722845b034a03e40c441a58f9a11c424c87d083131ec43dc84471a1211c409d87ba82fb018c03384ab08be12ac0318061007200f40c78187084905a63dc80f90f99052e0a58163840620f424888048297014c07bc0f71c4619ac33780ff20e6048c0a584910f69052e07c83030f0d03de02980f70faa03e483987be81ef0a9402980f682471f0c07c87da81ef018c03384ab08be41cc07b851b0246052c07c87d301561f6a0a5c7bd01561f0a091c4ab0203193c33d40f7889612ac33d84ab00c601840328067015614f40c781871a6d037e032806300c2019c02740539bba014a06ac7c30f560b2443340539d8a1f1c436805304c103163e3886d01f21f82029c86d0f8e021c07c82670fc1013e029804f00ea11c406240c78c5e01f41328366818b41cc06284a709261fea062c80b0922210205fc5670ca102ae306831c814f01f4132874a812b07e42c38fa880a7013c03a907300a6127c25387f680a720cc24e880a809f41cc029880f20e6014c027407f8096011c2b085570485014e02984a5094e1fd2029c04d009218bc220840f00a3127c25387f8809f0134024849d094620d4411862f1b6d003e000834910a1001e003815b000e054c00380570be217cc076800f009e0564003404f81ee2eaa007c03709b2135c0a5400780ae00041a48095016e01fc0038bc502ae182a003c0c5012a02b402b80ab018e001c14b87ad0dd22e545b0821f1785001e06380c5012a02b402b80ab000e08b43748b60800f031c05f809300fe029c00380c500ae013c02980510156000406a86e917a22f0c3ce8bcd067210b41b2868d0dda003c5cd40d5818e031402b80ab0dd22e52063c0bf012601fc0538007018a015c42e87ad01aa031c0808bc6818f21743d68093014e001c06f8157018d040626a8bd117a61e7431989b281bf055c16840d590ba1eb43c080d511fd029e2f385f1014e10f206ac85d0f5a024c038812b1eda0b4400380c701aa00045d2841d16f5035606a800109a6150420e897317223dfc26f8abe81ab305c14e8bf6818f000426984d50a82031c77780d51889031e000841d12e63dfc4c8407f818e025405c8057179e04cc062807e81ab137c4d540c7815603146fb8399018a025405b805701562f1420285c717a9031602b80bf097e12f45ea40bf812a02b405c8ba316e202ac0ba8e471775029e1c68f6c812b2cf4055817502fe2cfc7238b3880ff02ac0c74057816a02bc03f8f991672015c59e8ff902be2cfa02bc0b500fe015c7cc809316ae02bc59c822d168a02545a884f7017e011c38e80a6817f000426984d50076211426f8b42814f02d403f8b3f00fe02d402b80af167208bc0b18b4c80ff02f403f8057018a08bc1948c2280ff015c057807f014e08ac5b580bf035a058c5af40bf96d605a45ae40a7815e01fc053809516de000402b809316ea13642698edf16c6137c5b284f7017e07bc26c84d31dbe15542ae85f30bc22ddc2e387691de2001412183210ce502fe5b98b7509a613545b486331625029e057807f012a2dbc000805701262dd426c84d31dbe2d8c26f8037015613541cc80bf16ba029c5b284f7108e37fc42e8b69053a26aa05fc399000202bc03f809516de0ce402b809316ea13642698edf16c6137c01b80530156179c26a8049025237fc03a8b6903c62d9427b8a99017e1b9438b83b3102a100449486ed013612841b240bf8322014c02886bf0d721c7c0e08b87059214aa053c04b0f5a37fc42e407f80fe37bc02b409589aa135c7ef40938736095202bc6031e2207c2005c4d309aa031a004c3790d15000e1be868a8003000c80680031d32000c4298095030a134c26c8001039a002c622800903ba06cc60280051dbe029c10584ab0cf62de2005c00309a6135c7ca800100ae0754005809501260254000805703b2002c0e6800310a6061426984d9049a02fc2558b7909662f8c0d98005041619ea05fc2d70556025400180a717be05a45cb40a789a613640d9820b112a03aa049c09317d62e640b3816916ca08bc5f74093849a2fac126832917de08ac82e8baf02c208bc5b240578002073400580950aba134c2a784d900ae06cc0498221065230947748ba702ce08bc5ba4093812a002c000805709a6136476f8333180d015e04a8bd905ae0aac1588c2502d22e9a004cc4503b22f92000c00b0006214c1c48095007a134c26b8001187a311405e805700123e547c68d9706b62d540a8806d00e60ecc5de815f1f7e2e9434d80d50dfa0c141f885a50b52097460240098002040461b800b02fa02540018853187a02f4622838909a6135c7d78b8f00623c9434386950d460d6c1d983d100122d5202bc00309a60e2c00582c5014e070c0008b55012a000c4298c3d017a0e240be81230766365c02b8bbd03123efa02bc00310a60e2400080a716aa002c16281c302fa048c1d98095187a02f426984d900e605447d786870d26026410481b304262f92000c0010006214c7c380948003000c26984d70dba000c429809509a6135c06f800310a60e2400580bf0202) (ReplayFast.packedGroup 6 0x30242fb401398e2004c65742b5856a024403c8caa88633dec05144259a360cc46a740b3884a10c405c80b3189d10c662f80ad192d109605a80bd015e31420b8ccfb193a05c4670441b995e059c676411d823a044465b4415815e32ba1e8c39307a1100e648817f19ad062e0c5818d00e90f4606683d08803168428443f19a0e34d40af8cec87df0ccc1978d2487db18ac00643dd8e923a4a07ec03f1901035e06b80fc87b333c40b38cb287ab084400943d19ef63f6a001c04500050c6618c8a88877f0dfc70b43bd8a9e156c1e940cb842e032a1dbc043007e323a1d5c1d503be34321d0cd0f03a6348a1cbc16502970e5c0bc814a872f32240bf8cca8717329467e817119c90e2663983b51ae50e1e1ed83d5195900f6633803c826301f426a862d1e79019609880d100c90dee26985850ac50de63358a1086d700c47cb41cb818640bc1b5419b8336072a1bac6070dfe413a1b7c21309be0caa1b6c061139e282a030c06113920f9c4e1436799fa341c2d48d0a86cb12c42578d7886bf154c2a686e086b712442468a7e86af124c3d441cd896e147a0dfce15037e073456c4353846638dc2b1432b86a611c4460832b093e23621a9c32b11b2232c24788b0868b09a40d9432b86560d1445e88ca868b1244458432d99da3b5c69a432b8e7a0caa14fc3ad053d0cae44d9073111a03e446a431d829a346a185c5fd0dce1cb42718637033e0b140b142c98592186431c43058696376c2d842ed80e23a22175cda305be0032174c1ed03e6025216fc52d0a5d0b760f781eb04350b5e06b8836859700bc05b868a858709940b141e983d2058a077c0ef058a041215fc39b080d06be80b81fd04ce3ab42c281af20c10af606984e706a6101205fc315017d04fe310813e8577181420688930e0a1bd401780350ae63b2a158c30105f623c2152cfb304fe1adc35380d4802b005427f42a3802a1a3a150c01508990a7e00a85828533005433f4293802a0baa148c01520a509c600a8270851f00544ba428d802a40fa135c01504d509f600a8e0e84ab00541d541ff802a07fa121c0151be908fe00a82ba844f005471d421f802a3b92107c0151c71023600a808c83e300541a241e3802a37320eec015082900b600a802c80eb005403a408b81160ec20edc5f10bd217bc2f185d283b300541cc86de81d319640744009808a0022043c131010d075e01983be839b12ac15141c38cb20e8209fc605027d07062fd83bc835b01f46c740d5821e035206cc0d9106d069603e8888834301f4743419980fa39e20c9c07d1e59062603e8f3e82c701f4146412380fa0a4a082c07d051d03c603e84e881cf15e43a340df928a000206ac0d701e1002605e8008818b03146948183193903160b7816d195102ae16182bd01ce0412053c05b00b2063a04ac07d0521021e775818e80cf030c3744065802a1d9a031d00b0b6d01861f483e513b5014e2c3821b044206640da403d98d2084c69e403b80fa362201bc34b1ae5005601b8303002900e6189883e802b018c030806500ce013c01b801500721e1407c8787010e0c043c14015802a00dc01c864f0cb2018c01e806500ce388c3398053012a16242c287ef007614f41a580dd0a1e215479182df0f7e0b346b3409583f23ea2029c1f91f52388c00a8037007217ec03280670b12161429e85ad002a00dc01c87ed1b7e0bf43b58515082e21147b38f230f7900ee0b18790807300542538804806f00e401b81a500a600e401b80a7007602ac04a8791018a1e2401c8037002a11cc3c7849b031103161678601002a184c031806100ca019c807804f1c4d00ee04a8782806f00e4029803700761fc43cc81f91e7100e6062886700c6018403280670072013c0914039818a00e405387aa8073005406280530fe2219c32c8063007200f40328277059e0b8406f8cc51ace106c60d80d481bf11e433a40d5802a17fc320841d0e323b143e140c580a60bfc053847d0f41014e06a80ab002a018c030806500ce014c23b849f104d014e02981a500a6037c1a5806500c60b7c01d803d032603143d381a11a7d064e01c803b0515014e1a5806500c6037c16f801500c2014c0c981ad041209741668037007600f469f8c6b041e35320c9c60703261efa0d6ca5d012a1e4a029c34b00ca018c06f82df007a019c71180530f0a0b346b3867108be25cc6b2405380ca018c06f82df007200ec145834b00ca018c16f8037007600f4029879f059a34fc1098c6a80a700ec01e81a100a634fa0d2c0950f2d0356032806300c2019c02788670bfe0054309864100c600e401b803d00ca1f0c09180870f560b7406a81ad034a31ac62a8b490836107427041ad802a1964031806708be25cc33a8d6c834b219c091808701aa019403182dd0f561f0c0d280150c8206b40e083b50072070c66184bd1989070e2ff841b083a29420e0c039007a09fc66041ad807a12e425b8d67076a35aa0d2c86700c600e401d803d00ca019c06f8123010e0b7406a81a5197a34fc20e83b51a863c046a041a580c600dc01d806505ba0354632408784ce021a0c4c8011c461e2a0bec57909e9058e7118848829705d463d40a7814e407a07bc1871a49031602987a7058e1f02029c2cd059e1e7a00ac06300c201940338053002a013c062401580a6052c00a80f702c505a623a83fe82c7))) (q (q (ReplayFast.packedGroup 6 0x1884082423b8aba153c04e821d01da3eb439a85550aba07ac774823a816b02d452c4619837a1862338c00109a624341a589468ccf0bb423f41df8cce077c0ea8bec8ccf30640e98bf8812b0b442f980950aba005439f82188cc7005410c436f90d200042698c4d16b20dbc5f4465b972609fc5f446378002134c493890a85df18dc5ea420d841a0bba11fc4d909ae11fc11f815c8c8308bc53a463d97fe2e1231dc4cd066617ba31cc1ef0b8e40ca2f7c8690002134c2f7463786663022319cfe1037d188e6dc847e8c4300041a4854f09b207ac75146198002134c3f4834b102d182e2ae85f305e60862304cbe903ae2fea12bc00106923c7412b45ed8be6048c2ae854f043a086643a82191201033e2f680cf17a1180e000837f070230f2008cfaf002107b60f681628c032d4c61f836f17c517be5e08b4106de2f4a2f6c121023e2f1a020c04300822e622d0c5550a9e16842e5458180be01742c045a18da6173a08ec11d11bd15be2cd856e87530ea42d045dd8af2368a2eac3cf102915be2e886c70b9d120e2b78a0480070754001441b9b16014a0f1c2c703c6120c20d45d38de21e8c04b45ad9e320d922d4c5531c3d1686261888b12b90f261e4833c89d33a7410a421f8872013410f441b8b42106c27445858b0a24c229bc53713cd113e443887d090a21ea1c2c385089d168620d891a8b33291c1f18a868b0b23dc07c88e88b0703e44cc457789020b1a164c60105910dd6535837516390b1e16388e9059a24c2163c2cf058d15c64c580f9156515be57980f913410b1e49882c71339159654480f912fd107e20f8aca808b0114828455b81f225c22a0c623143514f618989628a6f2aac07c89888a570d040454511878a11ba284c59d04a64092270c3fd19ee060466543bd80fa14042e942ed80020d241de428588962332124c2ed1e6906e6124828503710b862f9873302450b760d084e10a11086e16e821b05060b821b2c52b06ca1442295c3651a710e4e1c990428a430344374451784ca041215fc0d30b8a0afa288c4ad1a690ff60ba817b19b50d5e1ab8abd09462a5a15ec2bd07f9140603e8f3c89ff154c11e44e3861a25b226fc32f1a310fce1fb83f300e90c5e0388316898f131c19383251a25131e6a5832f1a2911be2da846e898715442ab85ce81d703ac37844a1826a37aa237c5bd0ac511b66758cf109ee338a22ec39d07321732212c39d0732174220dc2cd059e239220ac5011669100e2438491150d0fc611482310ac50e5e0bc8c9482970e5c0a5816b098d05860b08e4087bb121c24880e9151102ae2fa80aa872f04dc1cb435b89260d6a0e1c6270385035e08780d687b3049447f42a18c1e0a821d0c56f08d90e562c6867c851f162414742558ac209521c7cd5102f633f21c3cbd702ca2efa1bdcea706d7124c2a5411d914203e444840b5823a02d2156d031055a126c24b8a7a855b2a242508ab2849f0944127807484930d140dc415f98ba05d462d4113822633ec0ba8ce0822705941f840b594c2296a017c4e3005e0dac0a882af0492138c017812f06d639ac2d284ff1ffa0544157815e805f138c1ee802f0226054c05a84e30493199c0b8416182da05ac6434113816a00bc2d2811309c639ac2d2815309fe057a089c3cf022503961c38662816b0564017c3d9005d02ce2888a20805f138c1ee802f06d6138c73586490b4a0e3c33384f900da13fc12e873d0e92386c2d18229045608241a78fc90bba02d43a280e518fe0cc405940e58732159205ac37b01c900fe26f8394805f169408984e307ba138c73585a509fe138c1b5802f00da391c0af402f86d6138c73585a5071e02d40948ec31d263fdc7cf82ad005e0adc01f84ff0a2e148408b824902c102d62718e6b0b4a13fc27180b506d712ec70340b7816e02e46ad4113873212dc22e40fd882a100a059cc7f022602cc07e8d2b20b231d41d0827b06d510560b58c7c87e305ac66a43ef898633ca1ecc47908a902d628b83d908de16a41df40af815e02d462943bf883634d2124c3ef04920cd46368d67077e34021f7c52b1a8d0d9e1f7842482bf145c1b3815f07e210542d48cf08a43148465f445d85da1172290ccc90b52331a0b8c1710a4232340b38cd4880f0e6420341618a2e0d9c0b08cae8a57010c0178c691aaa353c67e81d3077d14860b0815f190d105620a8cfc8a2f364468d451182da05ac6424345820a0d1414540ed8be617c40764509848604121caccdf02ea33e21bdc39506f503f602080fc872b0e5482144f980e613e2036c06d00d2116a27fc39d0a7613e6037845a89c722f422a44c382d6130a1d5c3ab09c513d62a7855d04410626775818920ad13ce2a68576823b146c28a8a5682270474089438f871e0dc2274c2c71309139e31d85d50c79086643a889e842b086410a43ab86620ca46b0404591562ca458a403f808a010c01f8ca0805f00c401a802f18ad03f602280fc82270eac65a81131971138e69383251a3d1386012906c89bf05940b58cd289bb1c6c430832a899b000410d8b47180e0dbc5ed41e391c60f02076c0ed03c5131e0b68c788987059466644b582ca333a08ec117023912ce021875c88e7030c14d446f9a3632940b38ce4882b346c0af8ce4815b02e40568cae817b02f420a43ab8232045c0878cd887430eac1d0444d9816) (ReplayFast.packedGroup 6 0x42b140b5800217da059c57113d102ae53b897d027e275a010c10b0212008403480a8814b0bec500409b8b3a24da012c02500560eb40ee4097894a29ca021c5fb1b7a1dc439687730e721dac2b3863f0c6a07041ca85250a8a1cec18181210086074c0ca81f71ffd025624f8b34812732640b6816b190502467918758811b0b3427d4083856e259200ac01509c205ac6684079894e29ea02bc16f09c10106020817b02de060c644404180820e5c67b404182ca05b4645403580020acc191401582ca0ff2008c5e90155003e04183c880170f0c1c940078c0e0e82002c60706090006000805f000a08940028007014e0002003c011000b00040028581009a012c02485e70be2134c26a85f908ae06f440e8813102e20642878a670f390016000804d0092179c2f884790bf2164c30c400189a6153c26a85e1000e003c005815b02ae005400286570e663ec42f780df000a000426986830962180200ac5f30bc217c42f3800f02a214fc0058007002a043405285e70aaa19843194015801e056c02b400b801e055c007800b02b60102005c015001e001c2a785e10166195c00580b8802b003c0ab8015001e00d40204015806a015c005801480af17cc2f085f10bce003c0a8853f000e199a00ac0350aba153c11084d909a6148c26a8533002a17cc2d08163043100d60ad800f800e003c02b803508ee001478282e111fe1e6c092809110ba078a01ac057001e001c01a80151e0a0b440674057801e001c2f984d309aa015c0028159011a026c2668123041a0cac23e80790d32220c43f887d05ea21da03cc00500f10236003808d001d015e2ae85f30a9e00d411080930136015a049c55d0a9e00d411085f309a6136429180578246198a01ac159001f001c0078095012600d4002873305c2015c34c847d0c6e1ccc0c385ee80af001417080b501d500d6003800f012a00d405282ed047d00d604980970126000401a8bd5172631345ac8057022e0e0c1b78fa30e6609dc1048f1d037605ac5fd824d1751025e168836e812b003c26984d91dbe03b434c800702a6033404b85f30bc217c42f3853f002a024c0918001069202542768683030e1c6c22782f911f50256003800f02a603b42f985e10be2179c29f809508fd03b62f985e10be2179c0a9853f001e001c07683cf016a11fa076c007001e134c26c8edf0be6048c075cdeb026a02e204bc4d309b23b7c04985f3024603ac34c80970a262f4a075c4d309b23b7c2f981231bd903362f985e10be2179c0a9853f000e003c26984d91dbe1574002873f08fd024e49f809301733e24341400f8aba134c2a780b9001e088404d863a801f1cd405c80070bce17c42ae85f30bc2054c29f800f019a026a007c54f0aaa02e400785cd0be6048c0038f7d0ba9003e00785f30246001c33c907305b102e607584d909a615742a782210a4602e2075c0070bce17c42ae85f309a613642f081530a7e02e429180cd800a188a05cc7350be608ea007c0070aaa153c07580ed0b9602e404d84f5019a0f3c203800e81db17842f385f10be61b4c226832f183903ae2aa854f0b9e03ac62184b117a9037e2e380a5000a11f46f940b58a9e178405a40cf8be6058c43482188173313400083490be6134c26a87610246196c4a040b5800a18e432b40b3873a3e8204dc5f309a6136433e81b6812318f4000408d89a613547ec89250a7101e62f98079010e18840914079800a0ac2022cf111bf1001e03c8007011a034c0498555097a179c33084b7097e01141fc89131fc23dac23882ac808b153c2f086570002134c26a8bd51892313402b8381023e1ca433880451f1a08ac18083030c11023600384bd097e0bba03cc007096e12f40074007811a0bb42aa800709720004269854f09aa01e449f85c9189a310c5ac80df076a02d2046c15b000e12e42aa854f00f2134c26c8edf0be6048c49f85c90942174a03cc007097212ec1774007800e00462608157001d001e008800702a203b423d8603000201e404880cf0166082417280f3011a08b40ef809b179e2d045e180b9076a12ca04dc47b01da001c0a8801100f2024404d80b38be61ccc0b1860a81370b940798641011902467c6812d1bd617bc079808d045e05940b78bb480f3134c26a8fb10e521abc03884d509a63ec47be904701e602343a4822f013619c418a8bc88023001c076855d0a9e08840a8847b0c160044020c0411f1a1cd2020c54f0aba0884000834909a6133419984dc802315742a782210bce17c42f984d309aa136429181631e2e0e4421b82af07de0ccc5d581751729001e23d80ed002a17cc003810505ca0862003c47b01da00540ae85ed09560244007800704160b8410c40078022180c00080350bce15542f884d509ae19cc334905d045e08ac003843b00820dcc0de8ac50fca3bbc059807905c237b203cc20905ca09dc03c40b38e121a1c1c285190165024626984d50a66082c158407984ae024459d807916b50246349825701222cea338c329184d17b62ae854f044217cc2f68105043117b62ae854f04420ac431085ec856317cc26984d90a4608ee0918f7481db11e423d815b02a608ec2f984d309b23b7c0918015043217cc26984d91dbe048c00a8001013a03b437c86990ce20ac41a58e08847711ec0ad8153002a17cc26984d9047617b410c85230cfb)) (q (ReplayFast.packedGroup 6 0x356c6ae8cfd18d232fc05b807b02360e3c06c86a70d521a5c3868fa51f8200f46aa83071f86355c7df80cd1abe3fc206cc90501b209fc6a783071a7904f609e814d02ea33f209ecd1b015b02b40b58ce4819b0ecc1da8f031aa9030611a8d46815b05940b78cfd1aa2038c7ee818506cd00b671b810b0181004e0568013015a0ad2011c02d004607f4699813d0b1208c40668479047e08146e08241078e0f146f7873f032e21bc0e9423b896212bc6b441d39b820f64050847d027a3f741d9820912460edc65d8c631a5e344469a8d2506fe074c08c823a8483370401682051a66008c6f7847908fa0534432831f0cee058211fc1511a6508ee056875c846300b46e08231040906de1188dc0805b00b409ec275027a395a016c2551b821624326802d036e0b6a016c0a103fa3c2c23c82551b8216243268141005a21940db83511ca60f4c2f282bc845b1dfc477422380be3fba110cca3053a321a10ac5150a1a285a106c399044507d60248e2c833715a42d5411d88f61a0c055811d08ee1204524411d88f61a0c2d28477023a02ac2408a4d030303a41b141558e9a362a08ec0ab022711ec2458682815728ac0558471093a28da055ca390156124c52040ab9bba271405583210ab628f2055c0ab147a044c4e28e6f1b0a22941818a3f0eda10d4074411385f20bec4528a3f142211dc1bc80e8815728f448382cf023a044c05581871472055416c8629073e28ec017803882ab0c0451f866d1ac504761868311138a3b144b84113947a241c16780ab1a3a0bfc17b82d9114a0a9c4e240ab920e0bfc17b88a5138a053416d408d8b320fa41f38a2c808717ec7af403b80761d2402140858ae602ac10a81af1211010e23880968077010c042802f09f23f24749803b1306023408e403b9cd613e47e484b71d2624a439280cf0bd61cf4117814b02a2041401d4085808611c427c8fc91d26044c0b0811d02a2021416e9037093e0b1a08ecd2502d6339a067c4250add015e2b9856d14b1005602b8014812f090404b849f048102ce0a9833e801f010c01c800f0cde09b4238847b03021cf4052c99f15e203e450140438072003c3378e6b0085023e03e901c808700e4007866f04da023c1fc837108e2010c39e80b303ea02942238d7706c208b2047c039011e003a04ac57f019d023e33784ca80871cf4021403b8a1221d2007c47108f6003c833849f08f611c4047800f833600ec238847b007211e43668095041a003c0aa811d0bb225b204ac8a3041a235c09b8eab0129083616c9037119e09844bd88d111ad047630281550ae6230c17d8dbb11ae1dcc3b881370dea1c0c39680070a823caa04ac303023900ee0cd847108f229344d08af30906098475581510076067c2be809515c5066e24f831508f211c401c820d0c0a088411d800f83fa1934129810b0416404c0a98eab1cae179410582530b3a15fc788800f12ca0a5469682df033508ee30984710c0a11e40558dbb0ed6105c6e2859709e108de1808908844329244ce8dd70c3a0c4c3b584171b8a165c544420d88f211c424f820d014a184c110859703e908b62c187588443371417d877d0c22271a10ac5730ada2912106c30f0a7904e60858e371bf502ae2ba8573114d00e601c8139041a22f43a4847b08e211e4055899f145e2ad45788447059a33bc7ae8d6c841b00e48398139007219641068203130611c423c8a4701562ac409d84fa841b00e432c847b074e04e401c847108f202ac3028dbd0ee21cb439e80b3094625fc54489a714e507d62b289d8827300e409c90730cb211e40fa8203015507d632c820308f61cf424c841e8303126424e8a7c827300e445e80391c8a04e43a4898309f603e424c873d13e104ee2688526827311e43a480ab0e7a04e417d8499138904e646b813b093239ac26589f30eb20f841ca40ab8c4e39ac26582e708260e347ef8d831cc1010e24c849d015500e623d8471008600e40478af480733d1c09c804308e200e42538a86807304e40218471007218140c0403988e218146de876b082e00e476287011339060625381f5061205ec0b78181018a33ec40f8ce083eb36f43b5841705122a2209cc20308e2010c09c8479149a36fc3b987390ae62bbc2418af309960f841ca8ae91e46142c2d58a8c8273010c2388479149a2bbc579851d15c604e476289a08273098404ac1af01030c0c46440439e8e127c106847908f607d40218b3314e228a420686f305f20bdc38988e112b61c0c13280950bfe02043188b228087010c17d89d480870aec1d18297042a237403e826511ae126409b813b0272044c1c389f7144e037c0218a1c842b0bec511420d893e3b140fac479114611ec83285730746235c6df813702ca1dcc0898d390dea177c1318cba810317fc1d1834b0a3607d404040e78c1a18b407341f7918a284449841e3840203aa03cc4a500f1025e253809683bf08dc0c14001800214420dcc0010371077600082b2838300041de41bd800211ba0ddc0010a0106de00083f0833300047dc4189800206220cac0010429060e000835280c7000403140c78002031a0b6c001053104fe000872a8243000432f40898002022208fc0011b9d045e0008b02821b0004332410b800239ca079c001033103b600082a881d700042db40df800210ca067c0011b4103360008d308173) (ReplayFast.packedGroup 6 0x33aa001c0470006046c0278049098a05fc6774051809e016402f8404809f016c02c8051023202fc02780df101d013e05f804f01b61fe424287fc809f11d402780bf09261faa027c0bf00a2043c08f80a701b615a42c7805b00b20134025805d00be1ff41f48d491aea039412285af0e82105c7b3804f0f6d03962c7804b008e365411c87ff0612186c27b8dc881b7014408840a7817e0144087811f00b2017412e803d048e029c3c640bf80a2043c08c811f024a02fc026804701ca203a05fc471009a012c05f812b08021414315850b05fa036a05fc605017d04ae415849b0ffd049623d847110e620c424d880881bf063c06f411f8222200a08cc10f00a2046208dc05b00b2011c024818f02c1029e05380de823304442cf87ff00ba017c29d804d0096011c024800302fe11b2088c04d008e039203fc31f00fe0d7c08f410f80a2011c02680e502220464136810e8233013402380e5100e016c00f805f0fea116c23c844709961f9c1aa8d7902b20e22088c04d008e0394403805b009a012402f845f12e610e46778d77085e1fd206fc047009a26940018049077e059c1eb8cea81b7207424b882e81af153427f405180a222f402880d7014e036c6ee87ca81b70124023814b0ffa006c00c82e3028e183c24687f481af014424e8491104a183c251881280a3035c02884950222016c02f80df01b6208a06fc11101ae037c247881281bf037c088c05101ae044408c84b903e9046624d88228223014424a80d680a3035c02884ab00b6017c06d848f0912208a028c68308e2014441a40d781ae1ff4087c10f08e21fe2087c80f08c2014206bc80f01ae12ac06fc05b00be036e22f81f481b3210c248880e81af122c3fa40cd92e6111440e40cb808e01240a540c9894e162a061cd2902ca3412060d05b02d612d205ec2d9089215dc6b640bb80fa090c05a40b7840e12044ff4099813202dc25580bd015e02b405d867b06c502f605780ad05ee086405b895701f2281c47640bb85ee254a05bc0af092601ec4ad40ad815e02b44f240af85f60c0447980ad892202662388e42808b07e41298045041501ee46e88f880cf23744ad40558afe094c4b28197043900763bc801c8067124c1e0401d92ae00742eb4031890e0f02013c49f04050076248891a8027133c692400981be10fa001c003193a05640018c9d02ae314c05b8ca7009a32b40258ca30092321c02d801d18ee004c64f8009004e38a47898d8b196613dc3ab85070f4a0c0442b4027803e017c1ac8c770092321c13b80d50d4e1c9c0258ca30026327c05b8ca70502043c0018c9d009a32b402e802709b63ab42758cb303aa13dc1be82cb0a5200f42d288208027084c15240099956000c64e805f083a08946584003809a32b40258ca30092321c00e805d0222000c0048c9f036238a410484db0026314c057864318ee00c46558339006607540e88055196600f41d983b5195e02b415f84b7196100ce0268cad19560ddc1048049190e044402d805f004e1d741da841d195e3c046584031809a32b40258ca3004e13ac65981d506fa1d741d982228027000c0048c9f00ba00740d88217066600f2004c0030092321c088804d195a012c651805b00ba00cc0e78013195600c43218c77054a019c10486a707a2002465740318096328c0018049190e314c10982a50181004e0258ca3039e00cc0248c8702220134656802706ee004c62980af04261a1c152869318ee3e9c0a88c8c8027004c63b80030c85004e0258ca3039e00cc0248c8702220134656805b00b2017402f82a500ce0824353843100120f3c65740038096328c0248c8700b6016402e805f013231dc00180af017602f401e8013193e0a9410483cf0861004e00c83cf0195000e13b8049190e026463b80d50d4e1b8c34b86a30062044405b8ca7009a32b40258ca300b6016400f805d00be009c0018cb30186327c14080c90d0e3c5465583390026136c756834d00f60ecc6578431076a314a009c04b1946074401e801d00ba06cc76f820918a6400c00940c9809a32b400f83770191030e13b8049190e026463b80d50d4e1adc0188111009a32b40258ca300b6017401381cf03221d3c0d380090d16314c26d8caf06ee0f34655409984ee01246438111016e329c0268cad0096328c00f805f0506327c06680c318a6084c3a781d70d6a0ddc34a8cab1f9a0262061c049030a030a066c185009202bc061c14f02e102de0258049190e088406180cd01ae02dc63b40d781ae0124643814902ea323206bc33119390336066827b18ed033613b864281933c5465540c38092321c0268cad085a32c421385928183190c63b40b78eb6035a056c1cf193e107465583cb1e0501ee20e8cb1026a12dc802406784fe035201ec0b7007a02b468d806700f60e2c061812b031d019e65f803d015a346c03d80b7071633940338d4f05ae1a8435580c101ae109c0568d1b00f6339405b8cfd0716030c01e8fbb031e357403880db0396355a060c03d015a346c03d80b70716339467e81731aa2019c6a7829d018102de056831c80f701ec0a68cfc80f7049401e847305363cd46ad80b7194a03246348eed02ae32fc03d803d1fb23ba46a781190d3e1a9406c40b787b6329203dc03d08e632946a8814d02ee33f201ec13d19ca11e40568d1b097e12ec0a6815902ae)))) (q (q (ReplayFast.packedGroup 6 0x3fe406b811d001a023a000c64d040216f42e385b504ce0bcc6d5806303060004027811d047900062da85bd011206f42e0800108d20ffc045833d00e605440158ea3024503d60a481ad03d60412031c20104ce0bcc092806f01261934762808f001a03d4095859d020a049c7fc823d00c610e2095c59d0a063fe42e2823c801b3b1413382f31b5608ac0cb800d0caa011c0d9412580d201c4133807d0c9a16d42e385bd017e04b408a812304020bcc04480a9047a065c00680491d4902fe07a81a08127099c05f8105026a048c0f58092817f04bc0498267023a04bc05f859d040208f47fc8e76823b07940f08162817f02fc08dc1ef03d10466082812303d63f2208ac2d305aa007a065c28701963a02083c1150cf503f6145812304ca3f2200cc6490031012e317804a81f73d0c49685d0817b192c05e40af88fa047202cc64f015d015e2b380568047016401140f799d205d468240e7855e177c087827280f716347a8406780f6019a05bc47b090e234a02ac0e700aa108405b40f188ee03b205ac4870922276202ac3b300aa19ac05a836d20e602dc24889e312be2b040c3844b115103b633580e881cf02d407380ff016a0f04073c0e71d2a12443b8872d20e62b044af40e78922278a05ec40f0286000a05bc683016b19641018055816a015405b84a313c902de23b80e700aa109c3a4847b08aa1a0c1b180bd1ec602da073c0e7016a11ec51240e780aa278c3a48969084e0ecc1e083e301f6061c19683171e6a042467040b58c9e02d42388683091a015205ac0b501ce280205ac0b501cf126402a40b580aa1d244b1813b1405015672280b500aa27d44f989eb1b1627b439184e513e102d602a8e4508f627d202acdbf0e9239144b089f3059a17ec32487710e5a39ac3ac8e590a8a0c044f689f111ea151c77b402980aa161c23d80290b4a02d433c8ebc816b01542c3802908ee11ec2d2868307ba3af204fc2ab0585015602a8ddd08f6027a059c0fd065e31fa04fc05b00aa027c23d80b31d8e40dc16c8683029a03da059c0290b4a1d32050c681066d027e7628055812a11dc02a847b0d0600a404e801d05ee280204ec4770b4a060202ac47b012a01d423b809d00aa2b8a04ec02908ee2b6423e8a4d0e462bca04ac487005901d623d805b89261a0a02ac0290b4a0552014c47b00521a0a016c47b0d0500a604a859d0052025427e8029012a12ac3358865005a01cc035825907fe1b2a016c095023200a433584ab0c8e016c016825302721b2a016c8650cd6161c32381f90b22094c10e86cb005a002c02a89651c9606d415580a680b7082c04a40539e0a148436540298232025425585870236170c02984551d224014094812f0c5e069409a805b005202cc0ae405b83f609bc254821c8053027405084550c5e3a5c323804900b600a403a85e508823f0c14683411e3613a40be40758b0e191c05a82c10c1a03c408389a91e420d1a02dc0490c5e191c02d8075058218340838d811e35014e04a811b0232014c2e1858704ca39b40d2847700fa19ac32380a701ce048c10584ab013e02740ca812501da01240df41259c6637ea073c15b0435029e28b815b0415014e04a8119023619ac2e18125014e014a059c1530415014e02984770255014e31780b300e614c41c88053087a02742fa8049038a0b02059c62f087210ec23e85f50582039c08340a78b8619ac25585870c8e021c7be8eeb014e11dc059815d08fa0274095862f087210ec10f834303f60ec405c412b895606fa073c0e70c5e3982059c1f9016504967c880950236170c08c84ab024a11cc0418eb6824b046c04a85c30b82006e08f8125095e0cd400d412589be0cbc2568d16823f08ec69084ad1a3d046e04a811b0736142208dc4ab04a6046c23e83ff2049046e508806b04b6027c20d411988ee02541b5866b06f20b64129820b02b20d9a088c9a104c22bca087c62f037503962228ab2812b11f423b809509f6121c2558209148e03a40c38a111b16106456e82cf069624cc17a850b15ca10247e18d67010e34ba04ac48708ee124c57740658b5201942ac40478b3a099c03e8ec5040219342bf809504a6082c8088e6d008e3c4405a83ed047902ee26084b90071000e00180ba8047000c011403b800600ea012c00300490196001806481bf000c16e40db80060fca06cc003049d0336001818a8197000c13c40bf80060762053c0030345024e00182a280ff000c14f4075800605b202fc00305250176001829080b7000c138405980060a3a028c00304d5013e001827c809b000c0ff404b8006089a024c003041d011e00181f0803f000c03a401b8962356200cc59b0171000e00c80490006013400f8439094a006a00fc003009e12dc24f84931049006e001849f10210066027805900be11c40b440038006080c06c807f0006080c028866f009e016c02c80470092012c341818f00320334049401980b60164337818f00360064307801e8097016c106401f828e032a001c11b000601fc00f847b0e921f143ee80f910d5007e00f8749009a0124722804b005e0bec3d987cf01f633ac2148cee80970bec3eb401f88e2017402783f50c92006c00c801f0762051c0f1804b008e0c7c11c405d809e011c02484bf0295000e001804700920582001c11b009e13140fa8823009a012400184290856) (q (ReplayFast.packedGroup 6 0x27d2083c00515e104060028a0281f7001455a40f5800a2c3a078c005138103b60028a0e81d7001455d40e9800a2cd2072c00514a5037e0028a9481b7001456740d7800a28a206ac005154903460028aac8187001453840b9800a238205bc00515e902be0028aec815b001423f40a1800a28ca04ec0051495014e0af816500a50236061816f02f633ea043c005020d007600e808d01f2239404384a311cd023604388f5094623ca043c005010e1a0c0468487015a1612046c01d010e1a0c07c849111c9021e00e808d010e025631388bd069d023624f8585011311c402d4087920603e44774075917a3912031c0050119012e324814b0082076c32e81c0805b001410c40298282395a002c063000a11ec3418f65005211dc201402980ea021c025802908ee00b424388c480eb01d4025802908ee11ec43d848710f901d62d28075012a018c025802908ee03a4462407580c6001475e854d1ba10016031804b000a00a423d88b700ea22e404e88ba80eb012c014800500c619ac7b18879010e22ea031c47b0d06018c2428063009600a423b847b092622fa031c04b08ee00a405b88c8809711f423d8683012a012c23b806305f201544e3406388ee0be4502848f13b1012e002809508f61a0c0318477009601d46d48af28097018c23b8da90096124c55b404b88f636a4025897304ce11dc7628eab028205440a980df058a046424989a1030e2b04630876504220282031c47705fe00744908493126a189c0768dd90e921612025c26700fa055c0a6804b00c500de2438682800b00b4089848108fa11dc044800501ca00dc0148477015e2b7c4628a4909f60fa47268e650e0a150c39c856a815f11ec0788678806f11dc3358a4d15c624d4579861701b6281432280d6800b0394213802908ee11ec00280d5015e15ec7b180b9125624240688455006d02be21384770e9202bc00e892f05b20b1c224802f1ad902be23d8477084e36a40688455189602bc27d8a4715ba185c06b40af805211dc057805505f20cac39181f6811309dc044400588ee2934002808912690016072847715c600a44648f6308162bbc2228e4d069600141f487050dea084c1dd40e581ca03ac014847705f22312075cd8b08ee03b421380ea81cb109c23b80e51b1603b4075c47708f606fa072c4771402377457940d78bfa11242058e4d0bb60014383825f01ad036e2fe844904ce102c72680050e0e035e0cf87631cfa058a06ac27708ee0222068c47708f625cc07240cd891a121c55940c986b60d5a05fc311062a138a04fc315061a289a046c5a5020d022e285850f0121021e23d8683011609dc23d808d010e11ec13b891912e6061c0788d38811b022c0788187059e11ec6928e9112e635b203dc61500f5022e249802908ee0bfc24388c881130bdc05f847b00b611ec3418ec502220c7c23d82d9058e00a421a808b011211f4046809e811700a421a847b1fb220846ef8e63011502fe47b82ff0052225a05cc8eb06ba116407d407b8a2a01ea058c50b0a2a0242008c5030daa071c146400984ca04c46c081c900120042013c0b9016200f426084b9001e12f423d847108f202ec01382030c0a129c51683150ae61944542861f0b4e2a0a05dc0c91516127c55640b9817600f2058c8bd0079027e29a8df31bd60c7c47f83aa8057142c28d82870055023e134855f0356058c0f2808e81270524031408b8b4636ca044c4c70652352a032c17902ca324a031c2670a91014e0b58c58809f142c10a8090808f0ea4235402b808e265c015891f1345011e02780471361013e02789ad00a626341368487134500ae029898d009e26b4136802b1361014e24689a3093211c44cb404f809e268c023820300a626bc02389b105f61cf44b34053809e11ec4d1404f808e26c4027832b05f237744b3404f809e011c4d8836309561694080404f805226ba023c02b093e265a015c49308e2268a006c5b30b7202e2005c00b0002132c1b286828017002c13380010b520bcc2e88151020a0ba4006400b8016099c1008e9a8017099c73b800b1da100367628fc88017099c082905d045e0582000c2670c9a024c0058f63001a0004069820103c60bcc0a8810500560fe4029402b88d20f1423f40018016099c000855905e6054409185591ff216742e5893d0bba08f2000c00b001a0d9c00085bb0056011c141804e80a70454007404f86ce099c13b803d06660c9c65d8c9d1a521cdc67080d50d4e1a5c0278c6302a639da027c0b107a9011e2dd802b00160034000826702460abc0b0400d8016099c00683f9019a046c07a82f30ab201940f6400d81a23cd437480be8017002c2de85c7000200340d082af016600ae71b813e801b12f46ee867508fa3b14390400b8b8216d46ee82670992055c0298104800300041338201008e0bca000c26704020bcc6d58063012601f4326800107ee002c0de84690a56022c21c841103ba1dea005c20100020fec1fb8f6304ce0bcc0a2847e8003018c1338001005600340058163011e411c0f9895c80170004015800d04ce080417980631ff216747b1826705e601f400582eb047a046c0a2804e80573d8c133820105e6018c03e864d021e0484044804f035200aa027c0db009e11fa044c64d021e099c1798dab013e0674015c14100910036326820101d6099c179859d0172) (ReplayFast.packedGroup 6 0x11ac71980a71c6e062432e811f00fe02ea00ace851afe00540108040803733fc2578cf48007004402e80030bea055c04c90730a91000e00880250c9211ac1d781570036000c04c401b8bd618a42a48098802300440a290730d06123400bc0010271004600c8017002201a4839877a8023006c00c801701c6013c742840f139a0c840818071003e0ebc0088e34803f006400b80e3009e3a14190810300de377400d905d081e192407389cd0c4e021c04c807d017a0d1419d80908037013c7428019002e41746e8829b0d0601ec02d801a8033033c22a8f19003e00cc8028129026600643ef8e330295006603d8059081e013c7428627007a006411980b2807b01fc0a28098803f00f4234864908aa189c00f803d081e3a5c00c814502a2012402681b901fa026201ece91009e007c0448455081e3c6415087df039a38cc0a582730286057404d80a2803f154c0278455081e158423581511d0a017c3138e971e32034c04f803d003e397409484411632103c3138649013201f414584ef017e06e2069c455009e08a474240cf809e374422a40838c52020a053ce37014d03360008ec501d20984078402986460adc01440b781ea020624380b680ab015408b80808197018c3a440bf8c92021a05dc001024d00a64ca80288073169401c400b801600a204dc09b005100360068028803300640144047808e00a205ac0cf005102c62848028815f169412440a7898600a204fc45d0051025e212802881271b2401440918a5e00a2047c9290051022e1368028811304340144087821600a2042cdfb0051020e6f3802880f7170c014405b8b8200a202cc5b90051015e2ce8028809f166c014404d8afe00a2024c579005101161298028807b1734014403b8b9200a201cc0870e7900ce0f981348057020c1914029800200a4057849d01a900a6238811309220352013c0d30b5900260988682800f11c40024001800e009c09e8303001200a401580070002129c457402b80520c0c24f849d006622d2014c039007600ac013847900120c0401488e9046e24442cb86250dad00a60038e6f06120024013860504ce00a401d808f060211e4042802b007a0124079862b0ca2129c5424043894e28b201ec0090056196404b403b9d8a001a01cc49f0057001c76280330256002400380330002009c23c803b202e06bc30281370126002c02b8dbb0ee21cb401c844306ea00f44f7802b1362194c4bd403d91ae29ba015c9ef0056139a01dc301045900ce013813d000d009e0038ddd0d060024003803709260002004c007028a0172003c007006602d4341854b00b6001e01980b5000e002401184a70631002624e849f0a6d001e17d8059017600cc0138265034a11e40408dbf0ee61cbc003818d02ae032c091819f0b6226f44fd400780660bec05a860500b202ec0048479010236fc3b584170086001c01189d90c263a2a003c76b082e1c3c3b887030ee61bd42b98265000e1944144804d09361d642ca87e313b9001e206904f0c6204dc0038a1a804f002405d80b500b200f40228027009e00e401d845308a20362027c059032602d40ab814d0a2e0c8c74180f6804f0d9c0138157065e145c2314045807a02ec2bf804506ce056425f84f30b9d011612980ba8087280424f8a26807b016405d808709721304053800e8013002417d8605064a0c9c05d80b500b202fc0d28045008600f418a820280870c4405f825301b2010c2b380b100f60bf404883911439011618a8a2680130c941938329061202ec05a805900fa0bec092803d017e094c12881a5031e2f5c6928009019614cc69d804f00870c5451140338066181419283270612192c05d80b500b201f417d80bf00121d640228315013e288c2b3807a806702d417d8043144e11c40218032809b0994309877101160c2a021c0b50112037405d805905f6010c50d8e710ee21c0c396847101fe16fc4b68265018e03344fb4043850e0134285852d01021d642b98615008611c44b940dd85f6081c2b380ef0bf60bec05a80591b761dc43b587030e5a105c144847101fe25cc560813b01ba25b2077c2fb016a016451384fb0c0a03bc238868281df122c41f8079018e25a205dc0b505f60c0c45080ef113211c424f80ba81df02d417d83030926228206ec265019902d617d80dd010211e417d80dd010203bc23a80b481df11d466e405985f60c04479849d00b103361f580ef123901e603c89f305f6045203cc141019a01e20a0c1451bbe2b342498079878204f403c8acc827f22f470d413d827a22f46ec413d8bd61b0206ec2fb00a9016602c88f6810302044e3849d1385020623889c90922270a011c0b700020bec5024001816e04fc2ce8001149a008c0404001816e020409e8935027e000405b874301362b8c28580dc827f04f449a8ed1016e2bbc18188c9035e2b8c09f8a4d0a3a2bca09fc1b7004504f618080b6827727dc06b86f7140a11d44ea8dbf0ee61dc431a87390e5a1d6431589e70336142c7348f2306d225b405e82c9003904d61ce8135003d02ee17d83de800b001405d4067800a019a04cc0050131029600280a48273001420f4131800a0a12096c005082904ae00286cc824f00148144125800a19d2090c00516450476002896a8237001453e4119800a2aa208ac0051595044e0028b068223001456b410f800a))) (q (q (ReplayFast.packedGroup 5 0x11d4092800d02c20314003868306ca0c5c007846b008e158403580291dd2002c00980930175003e32585e30bd2103c0cc400d800600240928007001e08bc053800d08d6103c064400d801a1a0a007c683011a00367238ff90b5900261bd8003a0e637740048001000e000c24380a48013001c0068682800f00040038659094e124c002847101bd001e00380390012000400b4009800e005434140078002001c004802107ca0342004c0090766003a004c0f5000e0f9c0684007803203d4004801b000e092c2a5401b804a006623c84710046002401080070ad20e8c7558137209e1c5437a873907720d2c09081af01720e94068400f88f20082004c01b001e006414b800905ee007200cc01b001e0a5c0048001003211c404a81010932043a00cc00101da121c00c8100804b11d405b401b80ce002601c80cc800f0024003801b004a00841f484ab00560bc40c38d79015e34e2015c44501b50096010800707d212ac00480d705e200941868fcf1ade0c8c0638066804b002404080068037002409680070956002400d802500cd006e74780078012001c07a4009802e3f3c00b80310056006c017800900c635e2018c017005600c4088848d01f500c600b802b0932121c0754017a0e6005c23880a4802f00ac8398499002d00ae0318e448043000401080e509220282010c0010042030c006803908e202740078297012a12640554021804211c424f8042804b031c0564021892622ca00fc1250075006e23a80030d060fa41f380a100720bec030401180ae01140158084801f00040078471001a00e445e874900220472007c683001e121c8398422801f000c00783630d050066001803900aa00b2008c01105f6006424e84990235006617d80390031004603a80370021006606580a48023004407c801920e625fa00cc07509221a0a008c0010021005603183628023046408384950b4601e40e18030801f04940318002801b04f40068157001a22f404784bf010617ac2a480b10059003604588bd0006020c0078e93001a0044070877702c1004645e8083001e00340458e93027e052c097822f012e116a006c08b117a020c0078e931cd604fc006814b045e13e425b80b4801b022c45e8083001e3a4c04785eb09f201b47e481050176391c63f400388e241cc02780110006005434180190c92003415087df01760b642a8801b023e077c032400d809e0044001801508ea1a0c00c800d02961cdc084831706ca047c02580ba801b004400186830032008402780151e22014c11783ef0466192400f85e90cc21194006803f004a415c054807704223d52012c32f0181007e0278015045e) (ReplayFast.packedGroup 2 0x1f4016400b80060494006816100121a0c23a800b062e04a41b2400b8006002409286830016009c23a800d02c20314003800f08d615442ab801506ca0ffc0398ee90026005c15c831b00fe004401640178006079c05d40158006401428f801e8017000c092800d02c2001c0058129012e117a005c0030012)) (q (ReplayFast.packedGroup 1 0xc00240078012001c0a6800b001a017404c400d82ae014406385488017000c0644007800600243258125000e00340628161001605142338011006a) (ReplayFast.packedGroup 0 0x384710002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24548 : (runProg 6 (evenMask 217) (s24548,get4 s24548 0) p24548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h47 h64 h78 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24548 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4538 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5563 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2079 u103 103),Z6462,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z206 65),Z5084,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1316,(R Z5725 u103 103),Z1316,Z1316⟩,⟨(R u47 Z2402 47),Z6910,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3339⟩,⟨⟨Z535,Z5338,Z535,Z535⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5843,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2660,(R Z7352 u64 64),Z2660,Z2660⟩,Z3708⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5458 u103 103),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u4 Z1833 4),Z6114,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2784 117),Z3884⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),Z5582,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6570,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z274 78),Z5114,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1358,(R Z5746 u103 103),Z1358,Z1358⟩,⟨(R u47 Z2418 47),Z6964,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3412⟩,⟨⟨(R u4 Z566 4),Z5382,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u87 Z1597 87),(R Z5861 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2680,Z7439,Z2680,Z2680⟩,Z3760⟩,⟨⟨Z882,Z5487,Z882,Z882⟩,⟨(R u53 Z1874 53),Z6206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 (R u87 Z2845 87) 117),Z4266⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4670,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1180 87),Z5679,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2241 u111 111),(R Z6669 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z361 68),Z5166,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1391,Z5805,Z1391,Z1391⟩,⟨(R u110 Z2496 110),Z7120,(R u110 Z2496 110),(R u110 Z2496 110)⟩,Z3517⟩,⟨⟨(R u78 Z633 78),Z5403,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1698 65),Z5970,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),Z7516,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3826⟩,⟨⟨Z941,Z5508,Z941,Z941⟩,⟨(R Z1950 u46 46),Z6294,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2902,(R Z4358 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4718,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1239 57),Z5698,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6788,Z2295,Z2295⟩,(R Z3258 u111 111)⟩,⟨⟨(R u65 Z418 65),Z5192,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5826,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2581,(R Z7201 u64 64),Z2581,Z2581⟩,Z3635⟩,⟨⟨(R u15 Z707 15),Z5422,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1782,Z6042,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z7699,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3862⟩,⟨⟨(R u68 Z999 68),(R Z5538 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,(R u121 Z2932 121),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4548 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z5567,Z1076,Z1076⟩,⟨Z2083,(R Z6490 u64 64),Z2083,Z2083⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z218 65),Z5094,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1334,(R (R Z5729 u103 103) u124 124),Z1334,Z1334⟩,⟨(R u47 Z2406 47),Z6917,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3353⟩,⟨⟨(R Z544 u79 79),Z5355,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1553,Z5849,Z1553,Z1553⟩,⟨Z2665,(R Z7391 u64 64),Z2665,Z2665⟩,Z3726⟩,⟨⟨(R u32 Z777 32),(R Z5463 u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1838 4),Z6138,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2789 117),Z4142⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1157 87),Z5586,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u47 Z2194 47),Z6602,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z3038 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5131,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1368,(R (R Z5750 u103 103) u124 124),Z1368,Z1368⟩,⟨(R u47 Z2422 47),(R Z7008 u64 64),(R u47 Z2422 47),(R u47 Z2422 47)⟩,Z3420⟩,⟨⟨(R u68 Z581 68),Z5390,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5866 u124 124),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2689,(R Z7460 u64 64),Z2689,Z2689⟩,Z3775⟩,⟨⟨Z892,Z5493,Z892,Z892⟩,⟨(R u117 Z1905 117),(R Z6230 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878,(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4678,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1200 32),(R Z5684 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2248,(R Z6686 u64 64),Z2248,Z2248⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z371 68),Z5171,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1398,Z5812,Z1398,Z1398⟩,⟨Z2500,(R Z7172 u64 64),Z2500,Z2500⟩,Z3572⟩,⟨⟨(R u78 Z679 78),Z5407,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1712,Z5985,Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z7622 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩,⟨⟨(R u87 Z961 87),Z5525,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1957,Z6314,Z1957,Z1957⟩,Z2906,Z4368⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4723 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),Z5703,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2330 110),(R Z6828 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z430 65),Z5319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z5831,Z1473,Z1473⟩,⟨Z2601,(R Z7264 u64 64),Z2601,Z2601⟩,Z3642⟩,⟨⟨(R u15 Z711 15),(R Z5428 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1805,Z6058,Z1805,Z1805⟩,⟨(R u53 Z2756 53),Z7718,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3868⟩,⟨⟨(R u68 Z1008 68),Z5551,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,(R Z6398 u64 64),Z2044,Z2044⟩,(R u121 Z2937 121),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4592,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1090 30),Z5571,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2123 121),Z6506,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z249 u14 14),Z5101,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1338,(R Z5734 u103 103),Z1338,Z1338⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6934,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3372⟩,⟨⟨(R u4 Z551 4),(R Z5365 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5853,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2669,(R Z7422 u64 64),Z2669,Z2669⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R Z5478 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6162,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2809 53),Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4644,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1164 87),(R Z5658 u103 103),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2224,(R Z6626 u64 64),Z2224,Z2224⟩,Z3060⟩,⟨⟨(R u4 Z340 4),(R Z5142 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1375,Z5792,Z1375,Z1375⟩,⟨(R u47 Z2463 47),(R Z7030 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3488⟩,⟨⟨(R u68 Z589 68),(R Z5394 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5870 u124 124),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2704,Z7468,Z2704,Z2704⟩,Z3782⟩,⟨⟨Z911,Z5498,Z911,Z911⟩,⟨(R Z1919 u103 103),Z6246,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R Z2885 u64 64),Z4314⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4690,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1211 87),Z5689,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2273,Z6725,Z2273,Z2273⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z378 68),Z5176,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1418,Z5817,Z1418,Z1418⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7179,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5412 u124 124),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨(R u117 Z2740 117),(R Z7659 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3837⟩,⟨⟨(R u4 Z976 4),(R Z5529 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u110 Z1968 110),Z6330,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2910,Z4390⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4730,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1277 121),Z5707,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 (R u78 Z2378 78) 110),(R Z6873 u64 64),(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,Z3304⟩,⟨⟨(R Z461 u14 14),Z5328,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1497 u94 94),(R Z5835 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2608,(R Z7292 u64 64),Z2608,Z2608⟩,Z3671⟩,⟨⟨(R u15 Z716 15),Z5445,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1816 u103 103),Z6078,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2760 53),(R Z7807 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3876⟩,⟨⟨(R u68 Z1015 68),Z5555,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2056,Z6418,Z2056,Z2056⟩,(R u121 Z2942 121),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4604,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,Z5575,Z1121,Z1121⟩,⟨(R u42 Z2138 42),Z6526,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z254 u14 14),Z5108,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1343,(R Z5738 u103 103),Z1343,Z1343⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6941,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3378⟩,⟨⟨(R u4 Z560 4),(R Z5369 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1566,(R Z5857 u124 124),Z1566,Z1566⟩,⟨Z2675,Z7429,Z2675,Z2675⟩,Z3741⟩,⟨⟨(R u65 Z843 65),Z5483,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),Z6182,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2833 117),Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4658,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1176 87),Z5673,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2237 u111 111),Z6646,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z347 4),Z5161,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1386,Z5798,Z1386,Z1386⟩,⟨(R u110 Z2492 110),Z7071,(R u110 Z2492 110),(R u110 Z2492 110)⟩,Z3495⟩,⟨⟨(R u15 Z614 15),Z5399,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u1 Z1663 1),Z5954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),(R Z7482 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3799⟩,⟨⟨Z916,Z5504,Z916,Z916⟩,⟨(R Z1945 u46 46),Z6266,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2896,Z4334⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4705,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1221,Z5694,Z1221,Z1221⟩,⟨(R (R Z2291 u106 106) u124 124),Z6748,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3211⟩,⟨⟨(R u1 Z392 1),Z5182,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5822,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7191,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3603⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5416 u124 124),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1762 u106 106),(R Z6026 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2745 117),Z7673,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3858⟩,⟨⟨(R u4 Z986 4),(R Z5534 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u47 Z1985 47),Z6350,(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R u57 Z2928 57),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5079,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1299 30),(R Z5721 u103 103),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u110 (R u78 Z2389 78) 110),Z6901,(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z493,Z5333,Z493,Z493⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5839,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2634,Z7305,Z2634,Z2634⟩,Z3684⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5452,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u4 Z1825 4),(R Z6100 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2780 117),(R Z7836 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3880⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z5559,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2073,Z6442,Z2073,Z2073⟩,Z2946,(R Z4524 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4540 u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5564,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z2080 u103 103),Z6470,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z208 65),(R Z5085 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,(R Z5726 u103 103),Z1328,Z1328⟩,⟨(R u47 Z2403 47),Z6912,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3341⟩,⟨⟨(R Z540 u79 79),Z5339,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5845,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2661,Z7364,Z2661,Z2661⟩,Z3710⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z5460 u103 103),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u4 Z1834 4),Z6122,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2785 117),Z4126⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),Z5583,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6578,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R u57 Z3015 57)⟩,⟨⟨Z277,(R Z5127 u103 103),Z277,Z277⟩,⟨Z1363,(R (R Z5747 u103 103) u124 124),Z1363,Z1363⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6970 u64 64),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3413⟩,⟨⟨(R u68 Z574 68),(R Z5387 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5862,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2681,Z7442,Z2681,Z2681⟩,Z3761⟩,⟨⟨Z885,Z5488,Z885,Z885⟩,⟨(R u53 Z1879 53),Z6210,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 (R u87 Z2847 87) 117),Z4288⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4672,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1181 87),Z5680,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2242,(R Z6670 u64 64),Z2242,Z2242⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z365 68),Z5168,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1393,(R Z5808 u124 124),Z1393,Z1393⟩,⟨Z2497,Z7122,Z2497,Z2497⟩,Z3521⟩,⟨⟨(R u78 Z634 78),Z5404,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),Z5974,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z7517,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3827⟩,⟨⟨(R Z942 u23 23),(R Z5521 u103 103),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1951,Z6298,Z1951,Z1951⟩,Z2903,Z4362⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4720,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),(R Z5699 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u46 46),(R Z6792 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3259⟩,⟨⟨(R u65 Z424 65),Z5313,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5827,Z1447,Z1447⟩,⟨Z2582,(R Z7226 u64 64),Z2582,Z2582⟩,Z3637⟩,⟨⟨(R u15 Z708 15),Z5423,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1787,Z6046,Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R Z7704 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3863⟩,⟨⟨(R u68 Z1002 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,Z6378,Z2032,Z2032⟩,(R u121 Z2933 121),Z4419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4550 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,Z5568,Z1082,Z1082⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6492 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u65 Z219 65),Z5095,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1335 u94 94),(R Z5730 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u47 Z2407 47),Z6923,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3355⟩,⟨⟨(R Z545 u79 79),Z5356,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1554 32),(R Z5850 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2666,(R Z7397 u64 64),Z2666,Z2666⟩,Z3729⟩,⟨⟨(R u78 Z797 78),Z5473,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1848 68),Z6142,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2806,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1160 87),(R Z5654 u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u47 Z2196 47),Z6606,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 Z3039 121)⟩,⟨⟨Z334,Z5136,Z334,Z334⟩,⟨Z1372,(R (R Z5751 u103 103) u124 124),Z1372,Z1372⟩,⟨Z2454,(R Z7015 u64 64),Z2454,Z2454⟩,Z3422⟩,⟨⟨(R u68 Z583 68),Z5391,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1611 32),(R Z5867 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2690,Z7461,Z2690,Z2690⟩,Z3776⟩,⟨⟨Z895,Z5494,Z895,Z895⟩,⟨(R u117 Z1907 117),Z6234,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2880 u64 64),Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4680,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1202 32),Z5685,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2254 42),(R Z6687 u64 64),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z372 68),Z5172,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1400 32),(R Z5814 u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2505 u111 111),Z7173,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3574⟩,⟨⟨(R u78 Z680 78),Z5408,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u42 Z1729 42),Z5986,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2736 53),Z7634,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3831⟩,⟨⟨Z967,Z5526,Z967,Z967⟩,⟨(R u110 Z1961 110),Z6318,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2907,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4724 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z5704,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2347 u111 111),Z6831,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3292⟩,⟨⟨(R u65 Z431 65),Z5320,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z5832 u124 124),Z1487,Z1487⟩,⟨Z2602,(R Z7277 u64 64),Z2602,Z2602⟩,Z3644⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5429,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R Z1813 u103 103),Z6066,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2757 53),(R Z7722 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3873⟩,⟨⟨(R u68 Z1010 68),Z5552,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2046,Z6402,Z2046,Z2046⟩,(R u121 Z2938 121),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 Z1093 30),Z5572,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2125 121),Z6510,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z250 u14 14),(R Z5104 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1339 u94 94),(R (R Z5735 u103 103) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6935,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3373⟩,⟨⟨(R u4 Z554 4),(R Z5366 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1560 32),(R Z5854 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2670,Z7423,Z2670,Z2670⟩,Z3737⟩,⟨⟨(R u1 Z817 1),Z5479,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1857 68),(R Z6166 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2817 53),Z4174⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4646,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1169 87),(R Z5661 u103 103),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,Z3072⟩,⟨⟨(R u4 Z341 4),(R Z5146 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1379,(R Z5793 u124 124),Z1379,Z1379⟩,⟨Z2472,(R Z7036 u64 64),Z2472,Z2472⟩,Z3489⟩,⟨⟨(R u68 Z590 68),Z5395,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5871,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2713 u124 124),(R Z7473 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3784⟩,⟨⟨Z913,(R Z5500 u124 124),Z913,Z913⟩,⟨Z1924,Z6250,Z1924,Z1924⟩,Z2890,Z4316⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4692,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1212 87),Z5691,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2275,(R Z6730 u64 64),Z2275,Z2275⟩,(R u110 Z3196 110)⟩,⟨⟨(R u68 Z379 68),Z5177,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1422,Z5819,Z1422,Z1422⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7186,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3591⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5413,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R u117 Z2741 117),Z7662,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3839⟩,⟨⟨(R u4 Z978 4),Z5530,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,Z6342,Z1973,Z1973⟩,Z2911,Z4398⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4732,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),(R Z5717 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2382 110),(R Z6877 u64 64),(R u110 Z2382 110),(R u110 Z2382 110)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u78 Z472 78),(R Z5329 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1498 u94 94),(R Z5836 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2610,Z7295,Z2610,Z2610⟩,Z3674⟩,⟨⟨(R u15 Z717 15),Z5446,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1817 u103 103),Z6082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2761 53),(R Z7811 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3877⟩,⟨⟨(R u68 Z1016 68),(R Z5556 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2068,Z6422,Z2068,Z2068⟩,(R u121 Z2943 121),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4610 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1123 u94 94),Z5576,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u42 Z2145 42),(R Z6529 u64 64),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z256 78),Z5109,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1346,(R Z5741 u103 103),Z1346,Z1346⟩,⟨(R u47 Z2415 47),Z6944,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3380⟩,⟨⟨(R u4 Z561 4),(R (R Z5370 u103 103) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u87 Z1590 87),Z5858,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2677,(R Z7433 u64 64),Z2677,Z2677⟩,Z3753⟩,⟨⟨(R u65 Z851 65),Z5484,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),Z6186,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2834 117),Z4186⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4660,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1177 87),Z5676,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2238 u111 111),(R Z6650 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z351 4),(R Z5162 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1387,Z5800,Z1387,Z1387⟩,⟨(R u110 Z2493 110),(R Z7081 u64 64),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3498⟩,⟨⟨(R u15 Z615 15),(R Z5400 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2717 u124 124),(R Z7488 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3801⟩,⟨⟨Z917,Z5505,Z917,Z917⟩,⟨(R Z1946 u46 46),Z6270,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2897,Z4338⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4706,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1224,(R Z5695 u124 124),Z1224,Z1224⟩,⟨(R (R Z2292 u106 106) u124 124),Z6749,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z398 1),Z5186,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5823,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2560,Z7193,Z2560,Z2560⟩,Z3613⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z5417,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1763 u106 106),Z6030,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2747 117),(R Z7677 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3859⟩,⟨⟨(R u4 Z987 4),(R Z5535 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z1986 47),Z6354,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z2929 57),Z4414⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5080,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1300 30),(R (R Z5722 u103 103) u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u110 (R u78 Z2390 78) 110),Z6902,(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u15 Z512 15),Z5334,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5840 u124 124),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2635,(R Z7306 u64 64),Z2635,Z2635⟩,Z3691⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5453,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u4 Z1827 4),Z6102,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),(R Z7842 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3881⟩,⟨⟨(R u117 Z1056 117),Z5560,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2076,(R Z6446 u64 64),Z2076,Z2076⟩,(R u57 Z2947 57),(R Z4526 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4542 u103 103) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),Z5565,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2081 u103 103),Z6474,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u65 Z212 65),Z5086,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1329,(R Z5727 u103 103),Z1329,Z1329⟩,⟨(R u47 Z2404 47),Z6915,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3351⟩,⟨⟨(R Z541 u79 79),(R Z5352 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u30 Z1518 30),Z5846,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2662,(R Z7369 u64 64),Z2662,Z2662⟩,Z3712⟩,⟨⟨Z758,(R (R Z5461 u103 103) u124 124),Z758,Z758⟩,⟨(R u4 Z1836 4),Z6126,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2786 117),Z4130⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z5584 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u42 Z2162 42) u46 46),Z6594,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R u121 Z3036 121)⟩,⟨⟨Z281,Z5129,Z281,Z281⟩,⟨Z1364,(R Z5748 u103 103),Z1364,Z1364⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6981 u64 64),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3415⟩,⟨⟨(R u68 Z577 68),Z5388,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5864,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2683,(R Z7443 u64 64),Z2683,Z2683⟩,Z3762⟩,⟨⟨Z887,Z5490,Z887,Z887⟩,⟨(R u53 Z1885 53),Z6214,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2859,Z4296⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4674,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z5681,Z1182,Z1182⟩,⟨(R u42 Z2243 42),Z6682,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z366 68),(R Z5169 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z5809,Z1394,Z1394⟩,⟨Z2498,(R Z7127 u64 64),Z2498,Z2498⟩,Z3546⟩,⟨⟨(R u78 Z635 78),(R Z5405 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1703 65),Z5978,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2731 53),Z7541,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3828⟩,⟨⟨(R u87 Z954 87),Z5523,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u110 Z1952 110),Z6302,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2904,Z4364⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4721 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1265 121),Z5701,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u110 Z2326 110),Z6795,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u65 Z427 65),(R Z5316 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1450 30),Z5828,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2585,(R Z7237 u64 64),Z2585,Z2585⟩,Z3639⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5424,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1789,Z6050,Z1789,Z1789⟩,⟨(R u53 Z2754 53),Z7707,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3864⟩,⟨⟨(R u68 Z1004 68),(R Z5540 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,Z6382,Z2033,Z2033⟩,(R u121 Z2934 121),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4551 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z1087 30),(R Z5569 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6498,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z225,Z5096,Z225,Z225⟩,⟨(R Z1336 u94 94),(R Z5731 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6931 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3357⟩,⟨⟨Z546,Z5361,Z546,Z546⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5851 u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2667,Z7412,Z2667,Z2667⟩,Z3732⟩,⟨⟨(R u78 Z799 78),Z5475,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1851 68),Z6146,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2807 53),(R Z4148 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4638 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1161 87),(R Z5655 u103 103),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2198,Z6610,Z2198,Z2198⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z335 4),Z5137,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1373,(R Z5752 u103 103),Z1373,Z1373⟩,⟨(R u47 Z2459 47),(R Z7021 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3424⟩,⟨⟨(R u68 Z586 68),Z5392,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1612 32),Z5868,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2693,Z7462,Z2693,Z2693⟩,Z3778⟩,⟨⟨Z901,Z5495,Z901,Z901⟩,⟨(R u117 Z1914 117),Z6238,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2881 u64 64),Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4683 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1205 u23 23),Z5686,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u42 Z2258 42),(R Z6710 u64 64),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z373 68),Z5174,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1401 32),(R Z5815 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2507,Z7176,Z2507,Z2507⟩,Z3575⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5409 u124 124),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨(R u117 Z2737 117),Z7635,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3833⟩,⟨⟨Z970,Z5527,Z970,Z970⟩,⟨Z1963,Z6322,Z1963,Z1963⟩,Z2908,Z4386⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4726 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1274 121),(R Z5705 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z2376 110),(R Z6838 u64 64),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3293⟩,⟨⟨Z436,Z5325,Z436,Z436⟩,⟨(R Z1495 u94 94),Z5833,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2606,(R Z7282 u64 64),Z2606,Z2606⟩,Z3649⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5430,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z1814 u103 103),Z6070,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2758 53),(R Z7726 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3874⟩,⟨⟨(R u68 Z1012 68),Z5553,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,Z6406,Z2052,Z2052⟩,(R u121 Z2939 121),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4599,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,Z5573,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6513,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3001 57)⟩,⟨⟨Z251,Z5106,Z251,Z251⟩,⟨(R Z1340 u94 94),(R Z5736 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 Z2412 47),Z6937,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3375⟩,⟨⟨(R u4 Z555 4),(R Z5367 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5855,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2671,Z7425,Z2671,Z2671⟩,Z3738⟩,⟨⟨(R u1 Z823 1),Z5481,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1859 68),Z6174,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2818 53),Z4175⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4648,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1172 87),(R Z5662 u103 103),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2235,Z6633,Z2235,Z2235⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z5147 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1381,Z5794,Z1381,Z1381⟩,⟨(R (R Z2480 u46 46) u64 64),Z7038,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3491⟩,⟨⟨(R u68 Z592 68),Z5396,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1623 32),(R Z5872 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2714 u124 124),(R Z7478 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3789⟩,⟨⟨Z914,Z5502,Z914,Z914⟩,⟨Z1937,Z6258,Z1937,Z1937⟩,Z2893,(R Z4326 u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4694,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1215 87),Z5692,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6737,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u110 Z3198 110)⟩,⟨⟨Z387,(R Z5180 u124 124),Z387,Z387⟩,⟨Z1423,(R Z5820 u124 124),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩,⟨⟨(R u78 Z689 78),Z5414,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1760 u106 106),Z6010,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2742 117),(R Z7666 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3840⟩,⟨⟨(R u4 Z980 4),Z5531,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u47 Z1982 47),(R Z6346 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z2914 57),Z4406⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5074,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),(R Z5718 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6886,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u78 Z478 78),Z5331,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1499,Z5837,Z1499,Z1499⟩,⟨Z2611,Z7296,Z2611,Z2611⟩,Z3675⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5447,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R u53 Z2762 53),(R Z7822 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3878⟩,⟨⟨Z1023,Z5557,Z1023,Z1023⟩,⟨Z2070,Z6426,Z2070,Z2070⟩,(R u121 Z2944 121),(R Z4520 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4612 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u94 94),Z5580,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u42 Z2151 42),(R Z6530 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z262 78),Z5110,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1349,(R Z5742 u103 103),Z1349,Z1349⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z6945 u64 64),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3382⟩,⟨⟨(R u4 Z563 4),(R Z5371 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1592,Z5859,Z1592,Z1592⟩,⟨Z2678,Z7435,Z2678,Z2678⟩,Z3754⟩,⟨⟨Z859,(R Z5485 u124 124),Z859,Z859⟩,⟨(R u68 Z1864 68),Z6198,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 (R u87 Z2836 87) 117),Z4188⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4662 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1178 87),(R Z5677 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z352 4),Z5163,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1389,Z5801,Z1389,Z1389⟩,⟨(R u110 Z2494 110),Z7084,(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3500⟩,⟨⟨(R u78 Z631 78),Z5401,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2718 u124 124),(R Z7511 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3806⟩,⟨⟨(R Z938 u23 23),(R Z5506 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1948 u46 46),Z6274,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2899,Z4346⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4707,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1234 u96 96),Z5696,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2293 u124 124),Z6764,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3244⟩,⟨⟨(R u1 Z404 1),Z5189,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1444 u124 124),Z5824,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2575,Z7197,Z2575,Z2575⟩,Z3619⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5419,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1764 u106 106),Z6034,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2748 117),(R Z7681 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3860⟩,⟨⟨(R u4 Z989 4),(R Z5536 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1995 47),Z6358,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2930 121),Z4416⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5081,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1302,(R Z5723 u103 103),Z1302,Z1302⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6905,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3331⟩,⟨⟨Z517,Z5335,Z517,Z517⟩,⟨(R u30 Z1509 30),Z5841,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2649,(R Z7342 u64 64),Z2649,Z2649⟩,Z3696⟩,⟨⟨(R u15 Z722 15),(R Z5455 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1828 4),Z6106,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2782 117),(R Z7848 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3882⟩,⟨⟨(R u117 Z1058 117),Z5561,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2077 u103 103),Z6450,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u57 Z2948 57),(R Z4528 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4544 u103 103) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),Z5566,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2082,Z6486,Z2082,Z2082⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u65 Z214 65),Z5087,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1330,(R Z5728 u103 103),Z1330,Z1330⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6916 u64 64),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3352⟩,⟨⟨Z543,Z5354,Z543,Z543⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5848,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2663,(R Z7387 u64 64),Z2663,Z2663⟩,Z3713⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5462 u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1837 4),Z6134,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2788 117),Z4134⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4626,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1156 87),(R Z5585 u124 124),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2189,(R Z6598 u64 64),Z2189,Z2189⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z304 u23 23),Z5130,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1366,(R Z5749 u103 103),Z1366,Z1366⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z6991 u64 64),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3417⟩,⟨⟨(R u68 Z580 68),Z5389,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5865,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2684,Z7455,Z2684,Z2684⟩,Z3763⟩,⟨⟨Z888,Z5492,Z888,Z888⟩,⟨(R u117 Z1903 117),Z6226,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2866,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4676,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),Z5683,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2245 42),(R Z6685 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z367 68),Z5170,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1395 32),(R Z5811 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2499,(R Z7162 u64 64),Z2499,Z2499⟩,Z3550⟩,⟨⟨(R Z651 u79 79),Z5406,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1706,Z5982,Z1706,Z1706⟩,⟨(R u53 Z2732 53),(R Z7577 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3829⟩,⟨⟨(R u87 Z956 87),Z5524,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u110 Z1955 110),Z6306,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2905,Z4366⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4722 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),(R Z5702 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2328 110),(R Z6805 u64 64),(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z428 65),Z5318,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1455 30),Z5830,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2600,(R Z7247 u64 64),Z2600,Z2600⟩,Z3641⟩,⟨⟨(R u15 Z710 15),Z5425,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1799,Z6054,Z1799,Z1799⟩,⟨(R u53 Z2755 53),(R Z7711 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3866⟩,⟨⟨(R u68 Z1006 68),(R Z5541 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2038,Z6394,Z2038,Z2038⟩,(R u121 Z2936 121),(R Z4472 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4552 u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z5570,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z6502,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z228,Z5100,Z228,Z228⟩,⟨(R Z1337 u94 94),(R Z5732 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u47 Z2409 47),Z6933,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3359⟩,⟨⟨(R u4 Z548 4),Z5362,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1557 32),Z5852,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2668,Z7421,Z2668,Z2668⟩,Z3733⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5477,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1853 68),Z6150,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2808 53),Z4158⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4640 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1163 87),(R Z5656 u103 103),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u47 Z2207 47),Z6622,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z339 4),(R Z5140 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1374,Z5789,Z1374,Z1374⟩,⟨(R u47 Z2461 47),(R Z7026 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3430⟩,⟨⟨(R u68 Z587 68),Z5393,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5869 u124 124),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2698,(R Z7467 u64 64),Z2698,Z2698⟩,Z3780⟩,⟨⟨Z908,Z5497,Z908,Z908⟩,⟨(R u117 Z1917 117),Z6242,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2883 u64 64),Z4312⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4684 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1209 87),Z5687,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2267,Z6716,Z2267,Z2267⟩,Z3158⟩,⟨⟨(R u68 Z377 68),(R Z5175 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1407 32),Z5816,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7177,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3581⟩,⟨⟨(R u78 Z683 78),Z5411,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1741,Z5998,Z1741,Z1741⟩,⟨(R u117 Z2738 117),(R Z7642 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3835⟩,⟨⟨(R u4 Z973 4),Z5528,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u110 Z1965 110),Z6326,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2909,Z4388⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4728 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1276 121),(R Z5706 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u110 Z2377 110),Z6858,(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3298⟩,⟨⟨Z440,Z5326,Z440,Z440⟩,⟨(R Z1496 u94 94),Z5834,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2607,(R Z7286 u64 64),Z2607,Z2607⟩,Z3651⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5443 u103 103),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1815,Z6074,Z1815,Z1815⟩,⟨(R u53 Z2759 53),(R Z7786 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3875⟩,⟨⟨(R u68 Z1013 68),Z5554,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2055,Z6414,Z2055,Z2055⟩,(R u121 Z2940 121),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4600,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5574 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z253 u14 14),Z5107,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1341,(R Z5737 u103 103),Z1341,Z1341⟩,⟨(R u47 Z2413 47),Z6940,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3376⟩,⟨⟨(R u4 Z557 4),(R Z5368 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1565 15),Z5856,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2672,Z7428,Z2672,Z2672⟩,Z3739⟩,⟨⟨(R u65 Z840 65),Z5482,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z6178,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2820 53),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4651,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1175 87),Z5672,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2236 u111 111),Z6634,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z346 4),Z5158,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1384,Z5795,Z1384,Z1384⟩,⟨(R u110 Z2491 110),Z7042,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3493⟩,⟨⟨Z599,Z5397,Z599,Z599⟩,⟨(R (R u32 Z1631 32) u64 64),Z5923,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2715,Z7481,Z2715,Z2715⟩,Z3797⟩,⟨⟨Z915,(R Z5503 u124 124),Z915,Z915⟩,⟨Z1943,Z6262,Z1943,Z1943⟩,Z2895,(R Z4328 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4704,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1218 87),Z5693,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2290 u106 106),Z6740,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u1 Z389 1),Z5181,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1441 u96 96),Z5821,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7190,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5415 u124 124),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨(R u117 Z2744 117),(R Z7672 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3854⟩,⟨⟨(R u4 Z984 4),(R Z5533 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z6348 u64 64),Z1984,Z1984⟩,(R u57 Z2921 57),Z4408⟩⟩,⟨⟨⟨Z175,Z5076,Z175,Z175⟩,⟨Z1288,(R Z5720 u103 103),Z1288,Z1288⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z6900 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,(R Z3314 u96 96)⟩,⟨⟨(R Z490 u106 106),Z5332,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5838,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2623,Z7298,Z2623,Z2623⟩,Z3677⟩,⟨⟨(R u15 Z719 15),Z5448,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1822 4),(R Z6098 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),(R Z7826 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3879⟩,⟨⟨(R Z1044 u23 23),Z5558,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2072,Z6430,Z2072,Z2072⟩,(R u121 Z2945 121),(R Z4522 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z5581 u124 124),Z1125,Z1125⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6531 u64 64),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z268 78),Z5113,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1350,(R Z5745 u103 103),Z1350,Z1350⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z6958 u64 64),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3385⟩,⟨⟨(R u4 Z564 4),(R Z5372 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u87 Z1594 87),(R Z5860 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2679,Z7438,Z2679,Z2679⟩,Z3756⟩,⟨⟨Z864,Z5486,Z864,Z864⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,(R u117 Z2843 117),Z4254⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4668,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1179 87),Z5678,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2240 u111 111),Z6666,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z353 4),Z5165,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1390,(R Z5804 u124 124),Z1390,Z1390⟩,⟨(R u110 Z2495 110),(R Z7117 u64 64),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3505⟩,⟨⟨(R u78 Z632 78),Z5402,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),Z5966,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),Z7514,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3823⟩,⟨⟨(R Z940 u23 23),(R Z5507 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1949 u46 46),(R Z6292 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2901,Z4354⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4708,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,Z5697,Z1235,Z1235⟩,⟨(R (R Z2294 u106 106) u124 124),Z6787,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3246⟩,⟨⟨(R u65 Z415 65),(R Z5191 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5825 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2576,Z7200,Z2576,Z2576⟩,Z3620⟩,⟨⟨(R u15 Z706 15),(R Z5420 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨(R u117 Z2749 117),(R Z7687 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3861⟩,⟨⟨(R u4 Z990 4),(R Z5537 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2000,Z6366,Z2000,Z2000⟩,(R u121 Z2931 121),Z4417⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5083,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u30 Z1305 30),(R Z5724 u103 103),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6906,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,Z3337⟩,⟨⟨Z523,(R Z5337 u124 124),Z523,Z523⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5842,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2659,Z7348,Z2659,Z2659⟩,Z3707⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5456 u103 103),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u4 Z1831 4),Z6110,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2783 117),Z3883⟩,⟨⟨(R u117 Z1059 117),Z5562,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2078 u103 103),Z6458,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u57 (R u42 Z2949 42) 57),(R Z4536 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24548 ok24548)
