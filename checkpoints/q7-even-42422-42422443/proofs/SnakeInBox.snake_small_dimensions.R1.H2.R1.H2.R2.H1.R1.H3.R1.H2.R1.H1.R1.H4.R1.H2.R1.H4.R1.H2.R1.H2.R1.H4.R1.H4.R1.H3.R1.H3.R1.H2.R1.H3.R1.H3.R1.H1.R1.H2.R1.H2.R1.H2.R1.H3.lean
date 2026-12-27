import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s16107 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 114358605185036) (lf 90117) (lf 90117)) (lf 16040386703) (lf 1013431976714698912) (lf 138553498591328)) (node (node (lf 1171471) (lf 90170020102166) (lf 1171471) (lf 1171471)) (lf 4228341815) (lf 16980484325) (lf 15301460022)) (node (node (lf 12416393367) (lf 11140562982) (lf 12416393367) (lf 12416393367)) (lf 6107553867) (lf 140203773386943) (lf 1135039062928654438)) (node (lf 8412526037914533249156) (lf 12691792317210438467608) (lf 3391835) (lf 1044959918857977888))) (node (node (node (lf 1597603) (lf 7010483402019495477262) (lf 1597603) (lf 1597603)) (lf 1450129) (lf 128108608413863) (lf 1080962878159061036)) (node (node (lf 9731956877) (lf 7231844337501482516506) (lf 9731956877) (lf 9731956877)) (lf 1597507) (lf 1974385) (lf 1144046255204073526)) (node (node (lf 10805797005) (lf 120958090969136) (lf 10805797005) (lf 10805797005)) (lf 5436465169) (lf 3195157) (lf 1022431474018287628)) (node (lf 7046766629) (lf 190221619118106) (lf 3309929) (lf 1022431476434206768))) (node (node (node (lf 1368199) (lf 118756785979406) (lf 1368199) (lf 1368199)) (lf 101167217918116) (lf 136905372803273) (lf 123157382692918)) (node (node (lf 10403094675) (lf 14899429402) (lf 10403094675) (lf 10403094675)) (lf 56630687948871) (lf 2056419) (lf 138553095569486)) (node (node (lf 2214813711) (lf 14496235580) (lf 2214813711) (lf 2214813711)) (lf 14430134467) (lf 3162407) (lf 1022405086275698708)) (node (lf 1417387) (lf 16980353243) (lf 3441023) (lf 1022431477910601798))) (node (node (node (lf 1138699) (lf 107762072190996) (lf 1138699) (lf 1138699)) (lf 12416622745) (lf 1941707) (lf 125358956773466)) (node (node (lf 83573018345606) (lf 118757993938976) (lf 83573018345606) (lf 83573018345606)) (lf 7047028805) (lf 136905708208312) (lf 138553767706714)) (node (node (lf 1843361) (lf 14899789894) (lf 1843361) (lf 1843361)) (lf 122610110881991) (lf 3162439) (lf 1022405086678351898)) (node (lf 130304007577765) (lf 53332287299617) (lf 16911876101) (lf 15235514460)))) (node (node (node (node (lf 548899) (lf 81373390077966) (lf 548899) (lf 548899)) (lf 1071961176731369614) (lf 1892579) (lf 16644866055)) (node (node (lf 79174434898054) (lf 10066821142) (lf 79174434898054) (lf 79174434898054)) (lf 17114325179) (lf 7584211047) (lf 138553095569462)) (node (node (lf 14563877013) (lf 114360350015526) (lf 14563877013) (lf 14563877013)) (lf 5436383245) (lf 1148555359906676926) (lf 1144052859924365424)) (node (lf 10846928731713944436742) (lf 136904298930377) (lf 3539291) (lf 1022413883442593828))) (node (node (node (lf 303109) (lf 87970459942926) (lf 303109) (lf 303109)) (lf 16174686377) (lf 9076843046387410583718) (lf 1026940573351362604)) (node (node (lf 10805715085) (lf 90170288537626) (lf 10805715085) (lf 10805715085)) (lf 14161584323) (lf 13577312605488510795824) (lf 1117010367815008314)) (node (node (lf 14832328845) (lf 104465953177656) (lf 14832328845) (lf 14832328845)) (lf 62128917192777) (lf 3162391) (lf 15234859020)) (node (lf 11342766245) (lf 9224371956933029675210) (lf 3375473) (lf 15235153968))) (node (node (node (lf 598033) (lf 82473304375316) (lf 598033) (lf 598033)) (lf 101167217803412) (lf 8855486620552901755048) (lf 16912908342)) (node (node (lf 12013723795) (lf 999890387479085088) (lf 12013723795) (lf 12013723795)) (lf 127008023044291) (lf 1126035161941164210) (lf 138554572144718)) (node (node (lf 4228128783) (lf 108864402407486) (lf 4228128783) (lf 4228128783)) (lf 981902380672499858) (lf 3309873) (lf 1022438071625023508)) (node (lf 1400971) (lf 140202833862875) (lf 138550008930348) (lf 15235334214))) (node (node (node (lf 10403029131) (lf 14899380244) (lf 10403029131) (lf 10403029131)) (lf 1116994424494424216) (lf 1958091) (lf 1080987067951743072)) (node (node (lf 1677910037) (lf 91270471270436) (lf 1677910037) (lf 1677910037)) (lf 13490512069) (lf 2089211) (lf 1144052858447970394)) (node (node (lf 2617548835) (lf 127557308317776) (lf 2617548835) (lf 2617548835)) (lf 135804250415255) (lf 3457357) (lf 1022438072027676698)) (node (lf 1062946280693907596) (lf 123710025212121) (lf 117656804573262) (lf 81373255860236)))) (node (node (node (node (lf 1204359) (lf 7305586271203111387150) (lf 1204359) (lf 1204359)) (lf 1369121227708629008) (lf 130307766132901) (lf 139653278654590)) (node (node (lf 3288473615) (lf 108861718052886) (lf 3288473615) (lf 3288473615)) (lf 12819308705) (lf 7449927759) (lf 138553498271798)) (node (node (lf 1269787) (lf 101166881374256) (lf 1269787) (lf 1269787)) (lf 12249124504285802479628) (lf 3211529) (lf 1022401787203895308)) (node (lf 1035920284480454790) (lf 1117015867454570648) (lf 3473761) (lf 1022413883576811558))) (node (node (node (lf 1351813) (lf 101164599672846) (lf 1351813) (lf 1351813)) (lf 12148170899) (lf 1621357445551554600) (lf 136354744074284)) (node (node (lf 14027071633) (lf 101165404979226) (lf 14027071633) (lf 14027071633)) (lf 1613893) (lf 1085498367919587504) (lf 9371954898024021098554)) (node (node (lf 14832279693) (lf 118759604551736) (lf 14832279693) (lf 14832279693)) (lf 132506252353681) (lf 3326231) (lf 1022405085873045518)) (node (lf 11879653541) (lf 9224371956382669815962) (lf 3252619) (lf 15235219512))) (node (node (node (lf 1384583) (lf 87970862596116) (lf 1384583) (lf 1384583)) (lf 34638307581975) (lf 892971) (lf 138550948823098)) (node (node (lf 7748434236364146507923) (lf 101165807632416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1035945575462789254) (lf 17114783975) (lf 1135026967226826838)) (node (node (lf 4228046863) (lf 14899724350) (lf 4228046863) (lf 4228046863)) (lf 6241689621) (lf 3227961) (lf 1022405086409916438)) (node (lf 33538124898317) (lf 1144037465621479638) (lf 15302295685) (lf 1044959922079203408))) (node (node (node (lf 11476885643) (lf 7674539171474529533974) (lf 11476885643) (lf 11476885643)) (lf 105015911211163) (lf 1663147) (lf 139653279023230)) (node (node (lf 2214797333) (lf 11006345252) (lf 2214797333) (lf 2214797333)) (lf 14027399365) (lf 16980590828) (lf 138555109933152)) (node (node (lf 8338730055520019054755) (lf 14899970140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8191327264458147414166) (lf 3490127) (lf 1022413883174158368)) (node (lf 11879669903) (lf 123710025179297) (lf 131950321729614) (lf 90169349013516)))) (node (node (node (node (lf 1335435) (lf 7231817309306648477710) (lf 1335435) (lf 1335435)) (lf 1450157) (lf 1044961022799544484) (lf 16913465479)) (node (node (lf 5435957261) (lf 120956346138646) (lf 5435957261) (lf 5435957261)) (lf 12752191648) (lf 1974511) (lf 139653278580790)) (node (node (lf 14698111115) (lf 107763951239216) (lf 14698111115) (lf 14698111115)) (lf 12322920480632667160590) (lf 3195149) (lf 1022413881831981068)) (node (lf 3825541159) (lf 1794139) (lf 3424615) (lf 15235072038))) (node (node (node (lf 319495) (lf 107761669537806) (lf 319495) (lf 319495)) (lf 101716973740197) (lf 136905372803303) (lf 138555109507116)) (node (node (lf 1543675923) (lf 999913476820959258) (lf 1543675923) (lf 1543675923)) (lf 125357748953220) (lf 1085497268139327664) (lf 9372026955618059157562)) (node (node (lf 120957017735308) (lf 12751192124) (lf 120957017735308) (lf 120957017735308)) (lf 131956429430928) (lf 3211553) (lf 1022438071222370318)) (node (lf 15637815465) (lf 761947) (lf 3416479) (lf 16845881406))) (node (node (node (lf 1384601) (lf 96766955749396) (lf 1384601) (lf 1384601)) (lf 1405154423445192728) (lf 1630363545496010794) (lf 16912908366)) (node (node (lf 810731505810817156) (lf 999906880153747488) (lf 810731505810817156) (lf 810731505810817156)) (lf 5973286983) (lf 136905775325369) (lf 1144052858179534934)) (node (node (lf 1319065) (lf 127556503011396) (lf 1319065) (lf 1319065)) (lf 188022394642454) (lf 3522875) (lf 1022435872735952918)) (node (lf 33538124849165) (lf 1843297) (lf 9060335670) (lf 124809469689944))) (node (node (node (lf 9887652990688889487364) (lf 7231844335302459260950) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1126002723126591642) (lf 892973) (lf 1008908577555300406)) (node (node (lf 5972959257) (lf 14899511332) (lf 5972959257) (lf 5972959257)) (lf 15638077641) (lf 210015244632126) (lf 138554573095024)) (node (lf 99517413499043) (lf 9076798001593970114710) (lf 3473751) (lf 1022425977802244128)) (node (lf 12819243151) (lf 123709890896033) (lf 125358956404826) (lf 122055186415628))))) (node (node (node (node (node (lf 155655) (lf 120955675049996) (lf 155655) (lf 155655)) (lf 855780697633505422) (lf 1013431976446263456) (lf 126459139104870)) (node (node (lf 5301739535) (lf 91269531746326) (lf 5301739535) (lf 5301739535)) (lf 8523341883) (lf 15906676909) (lf 131948912164918)) (node (node (lf 14563877015) (lf 104464745218086) (lf 14563877015) (lf 14563877015)) (lf 14698504387) (lf 1148555360443678942) (lf 138555109982310)) (node (lf 8412526040113556504708) (lf 136904298930391) (lf 3440987) (lf 15235022880))) (node (node (node (lf 7158066364012550996100) (lf 7231844330904412749838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1974449) (lf 135805189808295) (lf 138550546104364)) (node (node (lf 10805715087) (lf 7674566195271317061658) (lf 10805715087) (lf 10805715087)) (lf 4765294659) (lf 62129454063665) (lf 16913465398)) (node (node (lf 14832378011) (lf 14899609648) (lf 14832378011) (lf 14832378011)) (lf 62128917192783) (lf 3277077) (lf 1022435872064864268)) (node (lf 3825606697) (lf 122610379350171) (lf 3391851) (lf 1022435874480783408))) (node (node (node (lf 1630343) (lf 120955809267726) (lf 1630343) (lf 1630343)) (lf 101167217918100) (lf 136905372803241) (lf 15302295606)) (node (node (lf 12013707411) (lf 127553684439066) (lf 12013707411) (lf 12013707411)) (lf 98530627489893313900199942) (lf 1859795) (lf 138553498271822)) (node (node (lf 4228128795) (lf 14764703804) (lf 4228128795) (lf 4228128795)) (lf 14430134419) (lf 3260711) (lf 1022413882368851988)) (node (lf 11611234467) (lf 16980386013) (lf 3473791) (lf 1022435875957178438))) (node (node (node (lf 1006739467) (lf 108861583835156) (lf 1006739467) (lf 1006739467)) (lf 16711622837) (lf 1941675) (lf 1080983769416859738)) (node (node (lf 963853893275631750) (lf 120957017227296) (lf 963853893275631750) (lf 963853893275631750)) (lf 5973352521) (lf 1121531562716496056) (lf 1144039664308437082)) (node (node (lf 15100813465) (lf 118761215164496) (lf 15100813465) (lf 15100813465)) (lf 135804653084887) (lf 3293511) (lf 1022421579353014298)) (node (lf 792728653582860428) (lf 1585320401323098192) (lf 16912539702) (lf 1859806)))) (node (node (node (node (lf 1138821) (lf 5903633721598635327502) (lf 1138821) (lf 1138821)) (lf 1071961176731336846) (lf 1859779) (lf 16644866183)) (node (node (lf 1187857) (lf 999903580947726358) (lf 1187857) (lf 1187857)) (lf 2089151) (lf 8523751535) (lf 1144034160575987766)) (node (node (lf 12416458905) (lf 118758396592166) (lf 12416458905) (lf 12416458905)) (lf 6241787917) (lf 9408965512754617893054) (lf 139654890193022)) (node (lf 10847144904496058220550) (lf 136904298930329) (lf 3318163) (lf 124805576097828))) (node (node (node (lf 565253) (lf 90169483231246) (lf 565253) (lf 565253)) (lf 16174686353) (lf 9076870067985174806694) (lf 1135026964408254508)) (node (node (lf 11879456909) (lf 91269800181786) (lf 11879456909) (lf 11879456909)) (lf 14161600707) (lf 132507057660081) (lf 1135026965347778618)) (node (node (lf 10805747853) (lf 108863999754296) (lf 10805747853) (lf 10805747853)) (lf 62128917192721) (lf 3211543) (lf 1022398488803180558)) (node (lf 11879653543) (lf 9224371956933029675162) (lf 3408241) (lf 16845766704))) (node (node (node (lf 79791760605869320014184452) (lf 84672327663636) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 34638441930791) (lf 9150634525732254580904) (lf 139650057355318)) (node (node (lf 14161207443) (lf 91270202834976) (lf 14161207443) (lf 14161207443)) (lf 963880284776317062) (lf 17114800375) (lf 16913465422)) (node (node (lf 1812127759) (lf 999913479236878398) (lf 1812127759) (lf 1812127759)) (lf 6241853509) (lf 3424567) (lf 15234924564)) (node (lf 12550758563) (lf 140202833862871) (lf 12080701518) (lf 1022435876628267088))) (node (node (node (lf 10403045515) (lf 127553281785876) (lf 10403045515) (lf 10403045515)) (lf 33539064422427) (lf 1958059) (lf 138553498959968)) (node (node (lf 2214797335) (lf 999895885305741348) (lf 2214797335) (lf 2214797335)) (lf 14027399367) (lf 2056411) (lf 136354744500320)) (node (node (lf 11208532131) (lf 120960775323736) (lf 11208532131) (lf 11208532131)) (lf 122609976533143) (lf 3359055) (lf 15234973722)) (node (lf 1062944631225090188) (lf 123710025212113) (lf 119855827861582) (lf 82472767504396)))) (node (node (node (node (lf 1335431) (lf 7674521152677973508110) (lf 1335431) (lf 1335431)) (lf 1369155862660481040) (lf 128108474179749) (lf 138554572333168)) (node (node (lf 5435957263) (lf 999913476552523798) (lf 5435957263) (lf 5435957263)) (lf 12819243169) (lf 8523735119) (lf 1144037459110920246)) (node (node (lf 6107389979) (lf 122057602334768) (lf 6107389979) (lf 6107389979)) (lf 44535523106831) (lf 3227913) (lf 1022405085738827788)) (node (lf 1384489) (lf 1117012018962432152) (lf 3490145) (lf 1022418281623388198))) (node (node (node (lf 1613957) (lf 9529950222) (lf 1613957) (lf 1613957)) (lf 12550824099) (lf 132506789404901) (lf 138553767329836)) (node (node (lf 14027202705) (lf 10335256602) (lf 14027202705) (lf 14027202705)) (lf 109964384813188) (lf 8892402629997261095088) (lf 136354744188986)) (node (node (lf 87971266199692) (lf 120958627840056) (lf 87971266199692) (lf 87971266199692)) (lf 131956429430984) (lf 3359007) (lf 1022413881966198798)) (node (lf 12416524453) (lf 1810525) (lf 3449251) (lf 16845832248))) (node (node (node (lf 1646727) (lf 7231862348601457147924) (lf 1646727) (lf 1646727)) (lf 1396149973103861782) (lf 909387) (lf 1144016572014116922)) (node (node (lf 1243006692703223812) (lf 10737909792) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1646665) (lf 17114783959) (lf 138553767673942)) (node (node (lf 1288063580436119574) (lf 127556100358206) (lf 1288063580436119574) (lf 1288063580436119574)) (lf 1761367) (lf 3277113) (lf 1022407285433204758)) (node (lf 33538393350181) (lf 139653010940122) (lf 126455917895782) (lf 15235416144))) (node (node (node (lf 13624369291) (lf 999883789738131478) (lf 13624369291) (lf 13624369291)) (lf 1126004372998078634) (lf 9224444023323630321834) (lf 138554572701808)) (node (node (lf 3825410069) (lf 104464611000356) (lf 3825410069) (lf 3825410069)) (lf 14564270277) (lf 16980590812) (lf 1144052858850623584)) (node (node (lf 1351717) (lf 127558113624156) (lf 1351717) (lf 1351717)) (lf 9076798002144061571222) (lf 3244369) (lf 1022418281220735008)) (node (lf 12819243175) (lf 123710025113761) (lf 131950455947342) (lf 999895883695128588)))) (node (node (node (node (lf 1597579) (lf 7674539167076483022862) (lf 1597579) (lf 1597579)) (lf 11879686289) (lf 1062975421309026468) (lf 139654889193477)) (node (node (lf 3288604689) (lf 14899396630) (lf 3288604689) (lf 3288604689)) (lf 12752126112) (lf 17114718439) (lf 1080990361923141686)) (node (node (lf 14698373275) (lf 108863462883376) (lf 14698373275) (lf 14698373275)) (lf 1712209) (lf 3260685) (lf 124803965485068)) (node (lf 7046766631) (lf 190221686366282) (lf 3457383) (lf 16845684774))) (node (node (node (lf 581639) (lf 108861181181966) (lf 581639) (lf 581639)) (lf 101716973740181) (lf 136905372803301) (lf 1144052855360962604)) (node (node (lf 1812111379) (lf 114359544709146) (lf 1812111379) (lf 1812111379)) (lf 1630279) (lf 2023651) (lf 138555109621818)) (node (node (lf 120956615032972) (lf 13153894460) (lf 120956615032972) (lf 120956615032972)) (lf 1080987069898621072) (lf 3244321) (lf 15234875406)) (node (lf 15637881001) (lf 794717) (lf 3359103) (lf 1022431477776384068))) (node (node (node (lf 1646745) (lf 101165002326036) (lf 1646745) (lf 1646745)) (lf 1405154423445192728) (lf 1958125) (lf 1008923976355545174)) (node (node (lf 3691192343) (lf 107762877497376) (lf 3691192343) (lf 3691192343)) (lf 7047028807) (lf 136904835801273) (lf 1135030266030194778)) (node (node (lf 15100813465) (lf 114362497499206) (lf 15100813465) (lf 15100813465)) (lf 188022327394326) (lf 3244349) (lf 1022438071759241238)) (node (lf 59927477723173) (lf 53332555800657) (lf 123154362794038) (lf 15235481688))) (node (node (node (lf 11610988683) (lf 7674566193072293806102) (lf 11610988683) (lf 11610988683)) (lf 9224227823600260169882) (lf 16175177957) (lf 125356808290358)) (node (node (lf 5973155865) (lf 127554355527716) (lf 5973155865) (lf 5973155865)) (lf 15638143177) (lf 25636626494) (lf 16913465572)) (node (lf 125906229502117) (lf 1777753) (lf 3490135) (lf 1022431475360464928)) (node (lf 16040583345) (lf 123709622460577) (lf 1080983766396960858) (lf 9395732492))))) (node (node (node (node (node (lf 286731) (lf 14899314700) (lf 286731) (lf 286731)) (lf 1071961176731369638) (lf 1013430876934635680) (lf 126459139121254)) (node (node (lf 5301723147) (lf 96767089967126) (lf 5301723147) (lf 5301723147)) (lf 8523341879) (lf 16980484269) (lf 1080981565829988406)) (node (node (lf 10805780629) (lf 108862791794726) (lf 10805780629) (lf 10805780629)) (lf 14698504331) (lf 1148555360443678910) (lf 1144052859253276774)) (node (lf 8412526040113757855876) (lf 136903762043081) (lf 3473755) (lf 16845635616))) (node (node (node (lf 106501) (lf 7674566188674247294990) (lf 106501) (lf 106501)) (lf 16174686381) (lf 9076870068535266394310) (lf 1144013272942362668)) (node (node (lf 11879456911) (lf 999887088541499418) (lf 11879456911) (lf 11879456911)) (lf 13356277955) (lf 13577312605488510992464) (lf 139654889193526)) (node (node (lf 10403094669) (lf 127555160834096) (lf 10403094669) (lf 10403094669)) (lf 53331750412305) (lf 3293461) (lf 1022438071088152588)) (node (lf 7046832169) (lf 122610245066907) (lf 3457387) (lf 1022438073504071728))) (node (node (node (lf 204817) (lf 14899331086) (lf 204817) (lf 204817)) (lf 828761849185206420) (lf 9150666052579048063176) (lf 126455917625398)) (node (node (lf 14161191059) (lf 999889287967440928) (lf 14161191059) (lf 14161191059)) (lf 98531217821732469624815622) (lf 1859763) (lf 16644866126)) (node (node (lf 2214780943) (lf 1818684) (lf 2214780943) (lf 2214780943)) (lf 14698569923) (lf 3309863) (lf 1022418280415428628)) (node (lf 1400995) (lf 138553499295962) (lf 3506559) (lf 124809469542470))) (node (node (node (lf 1812045835) (lf 114359142055956) (lf 1812045835) (lf 1812045835)) (lf 16711622825) (lf 1958115) (lf 138553096306778)) (node (node (lf 117657945956486) (lf 14899478560) (lf 117657945956486) (lf 117657945956486)) (lf 7047094345) (lf 136904768684216) (lf 1135039062123348058)) (node (node (lf 15100813457) (lf 120960238452816) (lf 15100813457) (lf 15100813457)) (lf 122610110881943) (lf 3342663) (lf 1022431474957811738)) (node (lf 1062946280693907620) (lf 1585320401323032608) (lf 1080966174210916410) (lf 15571116136)))) (node (node (node (node (lf 1204357) (lf 7010438366023221690382) (lf 1204357) (lf 1204357)) (lf 1071961176328683662) (lf 1859747) (lf 16913301637)) (node (node (lf 1140973581) (lf 104463671476246) (lf 1140973581) (lf 1140973581)) (lf 17114325179) (lf 7584211023) (lf 125359358738486)) (node (node (lf 14563942553) (lf 14899527718) (lf 14563942553) (lf 14563942553)) (lf 6241689613) (lf 3514795) (lf 1022395190134030348)) (node (lf 88859811120682653817520134) (lf 1117015867454570696) (lf 3375457) (lf 1044959919126413348))) (node (node (node (lf 1155205) (lf 91268994875406) (lf 1155205) (lf 1155205)) (lf 12550840499) (lf 1908841) (lf 1135030262943186988)) (node (node (lf 14026940557) (lf 7674638252865355120666) (lf 14026940557) (lf 14026940557)) (lf 14161633475) (lf 132506789224625) (lf 9371927876426256826426)) (node (node (lf 14832378005) (lf 999913478834225208) (lf 14832378005) (lf 14832378005)) (lf 101553901350691461298454544) (lf 3277079) (lf 1022399588314824718)) (node (lf 12416524455) (lf 9224371956933029609626) (lf 3457393) (lf 1022421581366280248))) (node (node (node (lf 1187975) (lf 7969714097152671875092) (lf 1187975) (lf 1187975)) (lf 34638441930775) (lf 9150666052579047833768) (lf 125356809289786)) (node (node (lf 12013756563) (lf 96767761055776) (lf 12013756563) (lf 12013756563)) (lf 1035937878814244998) (lf 16712130791) (lf 139654889193550)) (node (node (lf 4228079639) (lf 114361960628286) (lf 4228079639) (lf 4228079639)) (lf 6241853461) (lf 3178809) (lf 16845537300)) (node (lf 12550758539) (lf 140202699612375) (lf 117659824873558) (lf 1022438075651555408))) (node (node (node (lf 11476787339) (lf 7010456384819777716246) (lf 11476787339) (lf 11476787339)) (lf 1414164371814563866) (lf 1859787) (lf 16644866228)) (node (node (lf 3825410071) (lf 96768029491236) (lf 3825410071) (lf 3825410071)) (lf 14564270279) (lf 2056379) (lf 138553767755872)) (node (node (lf 12013838499) (lf 14899937368) (lf 12013838499) (lf 12013838499)) (lf 135804653068439) (lf 3408207) (lf 1022407286104293408)) (node (lf 1062946280693858444) (lf 123710025212065) (lf 123154362794062) (lf 87970325725196)))) (node (node (node (node (lf 1597575) (lf 82472901722126) (lf 1597575) (lf 1597575)) (lf 1369155862660448272) (lf 1062977070778040516) (lf 1144046255808168048)) (node (node (lf 2214731789) (lf 114359276273686) (lf 2214731789) (lf 2214731789)) (lf 12416589985) (lf 16175194343) (lf 131956697071670)) (node (node (lf 12550627475) (lf 11811651632) (lf 12550627475) (lf 12550627475)) (lf 12322920481182758551622) (lf 3260681) (lf 1022407284762116108)) (node (lf 2751782949) (lf 9150593986187843141784) (lf 3514795) (lf 1022425978204897318))) (node (node (node (lf 122887) (lf 999903580410855438) (lf 122887) (lf 122887)) (lf 12550824083) (lf 136904835916005) (lf 1144039661221429292)) (node (node (lf 7674638256168252850316) (lf 104463939911706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1026930679425286276) (lf 1085498367919390896) (lf 1144039662160953402)) (node (node (lf 990879889287708812) (lf 14899675192) (lf 990879889287708812) (lf 990879889287708812)) (lf 123159329702032) (lf 3490079) (lf 1022425976594284558)) (node (lf 15637749925) (lf 6510321755) (lf 3187075) (lf 1859644))) (node (node (node (lf 1253521) (lf 90169885884436) (lf 1253521) (lf 1253521)) (lf 1396149973036613654) (lf 909355) (lf 123157382692942)) (node (node (lf 12147925139) (lf 999903581618815008) (lf 12147925139) (lf 12147925139)) (lf 4899528773) (lf 16577781975) (lf 1135039061854912598)) (node (node (lf 1318945) (lf 114362363281476) (lf 1318945) (lf 1318945)) (lf 48934106488855) (lf 3309881) (lf 1022408384944848918)) (node (lf 26941055082509) (lf 139653010940118) (lf 16912908421) (lf 16846028880))) (node (node (node (lf 7453250302387237781643) (lf 84672461881366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1126004372998078618) (lf 925805) (lf 16913465524)) (node (node (lf 5972893717) (lf 999913477492047908) (lf 5972893717) (lf 5972893717)) (lf 15638012101) (lf 2089087) (lf 138553902006374)) (node (node (lf 10773096719422698307588) (lf 15571075176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9076770979996205891734) (lf 3408215) (lf 124805307662368)) (node (lf 11879637135) (lf 123709890961617) (lf 16912539726) (lf 96766418878476)))) (node (node (node (node (lf 1335443) (lf 999883789201260558) (lf 1335443) (lf 1335443)) (lf 16174686381) (lf 57731273252903) (lf 139654889193479)) (node (node (lf 5436088337) (lf 127553416003606) (lf 5436088337) (lf 5436088337)) (lf 104465954111648) (lf 1958119) (lf 136355548889142)) (node (node (lf 981886983751221386) (lf 114361021104176) (lf 981886983751221386) (lf 981886983751221386)) (lf 6510223439) (lf 3162383) (lf 1022421578413490188)) (node (lf 3288670245) (lf 190221686366234) (lf 3506535) (lf 124806381404208))) (node (node (node (lf 1171591) (lf 8117504219226196017166) (lf 1171591) (lf 1171591)) (lf 99517816152213) (lf 136904835899593) (lf 102266661453878)) (node (node (lf 1812127763) (lf 118757591285786) (lf 1812127763) (lf 1812127763)) (lf 47834058006599) (lf 2023635) (lf 1144052856300486714)) (node (node (lf 120957017686156) (lf 13288128572) (lf 120957017686156) (lf 120957017686156)) (lf 1080987069898621072) (lf 3195173) (lf 16845488142)) (node (lf 3959791659) (lf 139103322218715) (lf 3383707) (lf 1044959921273897028))) (node (node (node (lf 1646761) (lf 9932603412) (lf 1646761) (lf 1646761)) (lf 171527639466008) (lf 1941731) (lf 138552827871318)) (node (node (lf 5838921751) (lf 108862389141536) (lf 5838921751) (lf 5838921751)) (lf 5436416069) (lf 136905708339416) (lf 1035953273251348570)) (node (node (lf 1319057) (lf 118760544075846) (lf 1319057) (lf 1319057)) (lf 122610110882003) (lf 3350935) (lf 124809469149206)) (node (lf 97318390292645) (lf 53332555800609) (lf 131950321729590) (lf 16846094424))) (node (node (node (lf 11611021453) (lf 999887088273063958) (lf 11611021453) (lf 11611021453)) (lf 173726931304492) (lf 16980517101) (lf 1080966172666970166)) (node (node (lf 10268893333) (lf 96768163708966) (lf 10268893333) (lf 10268893333)) (lf 647243) (lf 210015244632126) (lf 139654621593726)) (node (lf 6641602578041397330052) (lf 6510288983) (lf 3277145) (lf 1022435873407041568)) (node (lf 16040468623) (lf 1013431976714764496) (lf 125359359058016) (lf 104463000387596))))) (node (node (node (node (node (lf 286739) (lf 127552744914956) (lf 286739) (lf 286739)) (lf 1071953479747289230) (lf 1876195) (lf 16644866181)) (node (node (lf 9961593089371192508422) (lf 101165136543766) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1564859) (lf 1135039063399366828) (lf 1080983764853276726)) (node (node (lf 12416393365) (lf 999913477626265638) (lf 12416393365) (lf 12416393365)) (lf 6241787973) (lf 1148555360443547838) (lf 138555110064240)) (node (lf 1368103) (lf 136903762043033) (lf 3490139) (lf 1022408385884373028))) (node (node (node (lf 172037) (lf 999887087736193038) (lf 172037) (lf 172037)) (lf 132503030833297) (lf 8781695141208057757862) (lf 138550008266796)) (node (node (lf 14026940559) (lf 87971265249306) (lf 14026940559) (lf 14026940559)) (lf 13624713411) (lf 13577312605488510992432) (lf 125356808454202)) (node (node (lf 14832328853) (lf 12348522552) (lf 14832328853) (lf 14832328853)) (lf 7584096337) (lf 3326229) (lf 1044959917515800588)) (node (lf 7046897705) (lf 122610245001371) (lf 3285391) (lf 1044959919931719728))) (node (node (node (lf 335889) (lf 127552879132686) (lf 335889) (lf 335889)) (lf 99517749035156) (lf 9150666052579048063144) (lf 131953475846198)) (node (node (lf 10403111059) (lf 90170691190816) (lf 10403111059) (lf 10403111059)) (lf 127008023060679) (lf 1728691) (lf 16913301582)) (node (node (lf 4228128791) (lf 15570108476) (lf 4228128791) (lf 4228128791)) (lf 14698569875) (lf 3211569) (lf 1022435872601735188)) (node (lf 1532075) (lf 123710025195735) (lf 9060139013) (lf 1044959921408114758))) (node (node (node (lf 9597722763) (lf 118757188632596) (lf 9597722763) (lf 9597722763)) (lf 16711622809) (lf 2056431) (lf 1144034164200161370)) (node (node (lf 117657878806662) (lf 127554087092256) (lf 117657878806662) (lf 117657878806662)) (lf 7047159881) (lf 2072827) (lf 138555109883994)) (node (node (lf 1335331) (lf 14899871824) (lf 1335331) (lf 1335331)) (lf 119311441649815) (lf 3375437) (lf 1022435873004388378)) (node (lf 8707655931444491223180) (lf 1585320401054597152) (lf 138550948454458) (lf 78074720927756)))) (node (node (node (node (lf 1138823) (lf 7231799294908138962958) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 130307766132933) (lf 16913301639)) (node (node (lf 2214731791) (lf 107762206408726) (lf 2214731791) (lf 2214731791)) (lf 12819308721) (lf 8523735143) (lf 1080987063388209206)) (node (node (lf 14564139161) (lf 127554489745446) (lf 14564139161) (lf 14564139161)) (lf 12249124504285802479684) (lf 3178761) (lf 1022399588180606988)) (node (lf 10847144912192706764806) (lf 1008925627905540248) (lf 3440993) (lf 15235055652))) (node (node (node (lf 1220741) (lf 96766553096206) (lf 1220741) (lf 1220741)) (lf 12148170915) (lf 1621353597059530792) (lf 1080989266438127660)) (node (node (lf 11879587985) (lf 96767358402586) (lf 11879587985) (lf 11879587985)) (lf 8338874188302428700867) (lf 1085498367919587536) (lf 1135030263882711098)) (node (node (lf 14832377997) (lf 114361557975096) (lf 14832377997) (lf 14832377997)) (lf 132506252353737) (lf 3293463) (lf 1022401787338113038)) (node (lf 15637749927) (lf 9224362949183415074970) (lf 3482023) (lf 1044959920468590648))) (node (node (node (lf 1253511) (lf 999887088138846228) (lf 1253511) (lf 1253511)) (lf 31339772698647) (lf 9150666052578913616040) (lf 1080966177230815290)) (node (node (lf 14161240211) (lf 999900283083882528) (lf 14161240211) (lf 14161240211)) (lf 8486466154191170060422) (lf 16712130775) (lf 1026940576169934934)) (node (node (lf 4228079631) (lf 120959030493246) (lf 4228079631) (lf 4228079631)) (lf 5973254165) (lf 3211577) (lf 1022401787874983958)) (node (lf 1417261) (lf 123160269373654) (lf 123157383012448) (lf 124809469624400))) (node (node (node (lf 13624270987) (lf 7231817313704694988822) (lf 13624270987) (lf 13624270987)) (lf 105015911276699) (lf 1859755) (lf 16913301684)) (node (node (lf 5972893719) (lf 122056797028388) (lf 5972893719) (lf 5972893719)) (lf 15638012103) (lf 139105000063196) (lf 1135039062526001248)) (node (node (lf 12013854883) (lf 127557845188696) (lf 12013854883) (lf 12013854883)) (lf 9076798002144061571270) (lf 3457359) (lf 1022408385615937568)) (node (lf 12819243179) (lf 123710025179345) (lf 15301926990) (lf 999889286625263628)))) (node (node (node (node (lf 1204363) (lf 7010456380421731205134) (lf 1204363) (lf 1204363)) (lf 11216124826914660876304) (lf 1062977070778040484) (lf 16913465477)) (node (node (lf 3288473613) (lf 118757322850326) (lf 3288473613) (lf 3288473613)) (lf 12752191664) (lf 17114734831) (lf 16644866102)) (node (node (lf 14698111123) (lf 104465416306736) (lf 14698111123) (lf 14698111123)) (lf 12322920481182758551566) (lf 3293449) (lf 1022408384273760268)) (node (lf 3288670247) (lf 1117015867454455960) (lf 3408231) (lf 1044959919260631078))) (node (node (node (lf 188423) (lf 104463134605326) (lf 188423) (lf 188423)) (lf 837768498751226002) (lf 128108608659657) (lf 1135039059036340268)) (node (node (lf 1204243) (lf 108861986488346) (lf 1204243) (lf 1204243)) (lf 125357547602052) (lf 1085498367650955440) (lf 1135039059975864378)) (node (node (lf 120957017735316) (lf 127555697705016) (lf 120957017735316) (lf 120957017735316)) (lf 131955422724240) (lf 3178785) (lf 1022435872199081998)) (node (lf 12416589993) (lf 6510321755) (lf 3219847) (lf 2056252))) (node (node (node (lf 1646737) (lf 91269397528596) (lf 1646737) (lf 1646737)) (lf 1515577) (lf 614443) (lf 131953475846222)) (node (node (lf 12147957909) (lf 104464342564896) (lf 12147957909) (lf 12147957909)) (lf 5436416071) (lf 136905775456473) (lf 138555109851222)) (node (node (lf 1297089471455625232) (lf 120959433146436) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 188022394642502) (lf 3391803) (lf 1022418280549646358)) (node (lf 33538393350157) (lf 139652943790294) (lf 16912908423) (lf 1022438076188426328))) (node (node (node (lf 1155085) (lf 7010483406417541988374) (lf 1155085) (lf 1155085)) (lf 1126004372998013082) (lf 7584194605) (lf 139654889635966)) (node (node (lf 3825475609) (lf 118758262374436) (lf 3825475609) (lf 3825475609)) (lf 14564335817) (lf 25636626542) (lf 136355549839472)) (node (lf 1315073083908046852) (lf 9076798002144061472918) (lf 3424599) (lf 1022421579755667488)) (node (lf 16040468647) (lf 123709890961569) (lf 125358687969366) (lf 101164465455116)))) (node (node (node (node (lf 1597587) (lf 84671925010446) (lf 1597587) (lf 1597587)) (lf 1450153) (lf 1612349146718330950) (lf 139654889267326)) (node (node (lf 5436219409) (lf 7010483408616565243930) (lf 5436219409) (lf 5436219409)) (lf 12349472928) (lf 2089199) (lf 138554572144694)) (node (node (lf 10805797013) (lf 118759067680816) (lf 10805797013) (lf 10805797013)) (lf 7583965263) (lf 3178773) (lf 1022425976460066828)) (node (lf 3825541157) (lf 1558296054712582170) (lf 3178857) (lf 1022424879364341808))) (node (node (node (lf 1237127) (lf 114358739402766) (lf 1237127) (lf 1237127)) (lf 101716973625493) (lf 136904835899561) (lf 119858847760438)) (node (node (lf 10134659219) (lf 120956614574106) (lf 10134659219) (lf 10134659219)) (lf 56630687899719) (lf 2023603) (lf 125358956036174)) (node (node (lf 2214813719) (lf 13959299132) (lf 2214813719) (lf 2214813719)) (lf 14698602707) (lf 3260709) (lf 1022399588717477908)) (node (lf 3959775243) (lf 15101305051) (lf 3408255) (lf 15235317828))) (node (node (node (lf 7379454317793767374980) (lf 104463537258516) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12416622761) (lf 2056429) (lf 1008926175378800730)) (node (node (lf 84023517546404981246148614) (lf 114359947362336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 5973286981) (lf 136905708339384) (lf 136354744451162)) (node (node (lf 15100813457) (lf 120959567364166) (lf 15100813457) (lf 15100813457)) (lf 119311441748167) (lf 3547567) (lf 15234940950)) (node (lf 97318390243469) (lf 53332555735073) (lf 131950455947318) (lf 124809469722716))) (node (node (node (lf 774698310208405636) (lf 87970996813846) (lf 774698310208405636) (lf 774698310208405636)) (lf 1564735) (lf 16175177901) (lf 138550947823670)) (node (node (lf 10805780631) (lf 101166210285606) (lf 10805780631) (lf 10805780631)) (lf 745547) (lf 210015244632126) (lf 139654890029182)) (node (lf 8412490009117514285188) (lf 6510288969) (lf 3342681) (lf 1022438072430329888)) (node (lf 12819161231) (lf 1013431976714764448) (lf 1080987064931844192) (lf 107761535320076))))))
set_option maxRecDepth 524288 in
private def p16107 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a7251bc4d3133928d6460813f113528ce4148147102928c60d88184943b06e42244a1586020e6a502c3831429273600f80e0934b031c07045bd85fe0e7a2dbc04b0a8a085a1a1c37106de0d0c07045b5837211322d7c2a5059d0ef61de86870b5b0bfc4e645a7807628c222cc2fd08b116961978a048ab30a042ac444789d6111a279c4eb09e509ce27482728b4306dc2db459585222692069c02701a505de014817682eb00a40ba4079804a01e206fc03701bd021e01a8086831700e40c5418d807206320c4c0390311063e01c818e858b00ec16242c380760b0a299c5bd0a65150e2d385428a7f169c29f451b8b4e146a2bdc5950af514d62ca85348b1716bc2d2457f8b5e16b22aec55d0afd15962ae85648a93162c2d045458b1615222a0c58b0a89145e2da85408097145c02545118a22012a287c50f0095279601e8a1c938b00fc4e24977807a25da2c9c4e90b2513c627384f093c713a44f249c389d2278a4e0c041138500be01789c09377010c4dd49dd807e27724dbc49309ed031627580c489db13b44db49b1835226c24d6c1af13592676274899c832301040c842cf80860b3a166c04305990b2e02182ca85a3010c168450789d2141a282c4e90a09142627485088a0713a4281417f806205fa1d6c4eb07590eae27583aa84f713b413d43b189d60ec21d4c4eb07510ebe27583ae82e310340b842af88160aba215c4090855038e01f80e281cf00fc07340e5807e0392044c03d011101fe016807e81b300bc06c40e1807e038220bc407082d106620384188853102421444278812109a212c409084905f6018817c830b00c40c24181806206020c1c03103050ace01982b2856f00cc15b42b580660ad215cc033057109d627682748837101c20d44ef89ce13ba510c03d144121e60188878882b11ec20a49e989d627a23f8c1d703a61fc2518c2d7065928be0a0882e80df01bc23948ab9156232c0a0882c945b211c0a088c2945713240688a2494530d041a18022944f234c49f83e112812896237846d00ea16ea511c13d026e01a403f4a21814e287250fc4bb09b928760378088943710ec26e427184e211ca155c2ab1433010c1b84a1785fa0c7418b4a15899e1382155c4cf06e20dcc15582cc935f1014450c389135d21e602880130301208e4118879029622822afc4cb0abd284e21c8495096115be2d7856e94230e8c08e460d806610543064a0f846e1322506c02f0062098c1244a0b88d612d2504c1950f2d16c6267838309b915ce24c822309611056203843b0829107e247841e8a2716c4289804a865b0cb42b9804a93f3012c4fc817493fb040402f45298b6a14a24d7c38b00bd16de08589fc8a4316dc29045198a3226bc10b4a078a76055a36dc3b907761b6a502c38b14070cc402f45b3807a0104103454b8b66152a28ec5b50a3915e61ab8579083d28062db851893ff04344fec0af00bd27ee17b84dc93f314f428845738a2616c42b94227844e017a4fbc10f00bd27d6111829c93e708ac114805e92f71264104455f89d2127c4bd45598226262c1ce85590abe16222d1c4e909a2126c282427384e614122bbc5b30aed1166246831f08b2168c18a45718b2a15c24f8c55f0ab1166e2d7859a93df044c1cf47c985821f224f6c11b04ed15ae2de856a93d7123c27b49e988da130c1d749d381ba09524bcc2c1083d25de052808889e311f4278427989da25dc13c8979046608d44e945158a2a012a4bbc4ed08e2072c0e689768b7314ec2a8c5b10aa1168e2d185b90ad915562c5855484e712fc13949e7893212d22d2c5a508b1279624b850289e70ef427949e389a6140a4f0c2c112c1274627684c7046608d44e883b093bf0c7c254427789da071c143827693b7276c2bb450b89da071c146849f04e612fc28544fd892613f22c9c4970a1114362868592937b012c4de825c93bb031c073439189da09da1c6c37d06b10dde1c6805b07210dc61bb84bd06e1276e2d985c093b3123c27c497b851a14122c3c58712f613fa4ebc50d0b0d275627682788b0316e42c049d3860a27461818022939f16642e045bb8816103401145698b5e15a22d4c5bb0b5127361dc839a9397122c27c45998b6616624e4c46b08b607922bcc59b0b5e15e24e3c4590b0a16bc2d249c5820603824e1c49d0321270605f80d8937f12744d049bd8aa614562d3851493770a9416649b9806206a40b58180818b0cfc1d540c3818a030c26449b7845a09ca4dac2eb066d0d8e25f84c706dd0d761ae8363099126ce017810700bd26b621082ef135926c60b5817e935b01044d6400583460962000c0050002067c0ba49af8b6e151a4d6c19100420b3a4d5c2eb067526a602182ef00bd269e47384a311bd269614788cc934704ac123453d8b6e14f24d0c1a9008205ac0c845618b6a15824cfc4e90996267624f828b0a09266e273848109e1266627383c309e5265e132826700bd13fe14284fe932b0be402f498980aa0e3a19cc98907c50cce19980570671264e18e82fd0621111e22383b09323101c20a498f84c6090a4c6c4e7078213ca4c5c11304d926262dd858c930f0bfc1cd498589ce13ca4c1c5bf0aaf16e42ab498189ce13c24bfc3bb063a0f8a4bec4ed04e516ee2de85ba92f714342e24979875e131c13c4977875e111e1a2834700451116222805d088d) (q (ReplayFast.packedGroup 6 0x27461768392935b0d3c42045af81620cd2211c34f10710d9e01c882d007620ec39e873b0b5e040c1b382ed01c6007c5318423059d16be2d7803b10760dac42246098a72148406945af807220b401d883b0b5e108c39d873d14c6039a2d7c039105a00ec41d85af13a226844d684190c1127464d689d1020213924e8c0e3135a00742728913835a0642210c42108461372017c0fd005d23be0b5817c8d3f06ac0dc8428846708cc34f47f9816202cc14d44478ff223bc0ea8912839b131c4e841cb88e2072c0e684468807100c0b1816515521104555c4b7052a1392554c99700be110c2724aa7844a12c2552caa509ca0e241c584b993e612de25c845b096d2a9619883ef065e265c2724aa3820203924e8c3b1060a2742550c33f06dd281e2898a06953f0bf418a40c5878e031254ec097042201e4500854689ab135421244af886612542574a9b892e270a281c3c90a052a660da8184952f0bd415c458f8ade0c521f1c5770b1e0f8a54ac48b08ea0c9c2524a93897e09020bdc17b0906079206ac23101aa090a548c5a909ed27ae24189ea8c5718b41da862a8c1b110c306805e89af135c2644a8f81c6298e06580c9099111262248a63089d2a3606982590aaa14920c5c41d03152a2e28b81888acb11ec22545318aca14c2544c3e112d92a1e02c8394950b02cc19e4a83815a0cea540c007031129fe086839492eb128c4ba4a7d833e00a401b80ed0a2929c60508a7094f7104c15a40cd819a132253cc16d030129de1fa838e810f018c043406780ce02840444a7583620602196c2e307c202741964a7388260ae2538c06700fd214e013802b0052214a2d7c2e90b5d05d60b4817494df077c0bf428985120e8c13b452b81fe03921ccc0d30a4214aa144c39905121b941e183d29043052c410439b845a260423189d4851309cc1cd83a3051209d41c884bf08d61412536c51b0a45296e06380e288a70374129439994b60e642294a6793ae17145334485890a26021ccc3c3073129ae14284fa87330e641e94a67850613ea229c39908a5296e1cc8a5b07860e644bf4273851209cc4c04983838207a232bc1c10411142e0bd824688af0c7432b445387660b44372850b0d6e0a040898a670e1211541cf845708a6262c4c184fe88ab0a0422a450b8dca296c168850b0e120a1445bc8b709f529a610c829e94cf296c51f4a6580ce008a531c4cd085529862668a4c94b7296c3724a5f84320a6a52ec4cf1499296e1cd83b305a21c243648a5314b316fc2c08a1494af086452ac287053513b614384ec94a7124c27f439b878a0ecc16883cb0dca1b5436480dd06020e6c2c1854b0aee0d6c15d82c10e0213442d1849b085609fc528c18704a9293e2658a4c8d430a243504a4d84c61382525c0dd05820d6a524c0fd01c128e611689d488ab16244eb89f10b8a262c22a84fe8b0f044c2ac839d08aa161a4f5c17b082d1ae614086b893b7020410444ed838e13b24bfc99d09a60f3a1c6c0dd071925f623881e891bb040c072427388b6118c13946a1893e071c139469f839625f234ec05506791a6e11682428d2b03fc07046878a421442342c17b0906106a168c69f13320b4227cc3bf07fd0b4616884f885530aa41594683850e28121acc9db06b1191e00c8236877b10b415d842485a30b4434e432181060bf4190831685a31a0c51c86a105a226dc2df85810d3e0ef434a42d185a228e41ea8695099a10d426e83610bbb12742124599823609e2279c2a505950ff617d8424868722dc27b431991be2374189882885a31a0c18c864709e60b4434d85dd0d0a0b044b082ed05d60efc1fe43198d061a7434383010c8e13cc168869b07120d0c34282c10632258435082eb13d60ff42cc85be8687191c168838909e6016c267834305d6256e0b084028c8f13e4279c69d0d3613cc323468f890213ba323c5dd0d0a0b4434d868307aa0b0434e86830d1e132c199831d12b60bb417784dc8bbb0b4434e84cf070a137421e86948b3b098c272459789be0bec270457b818e15d608080e089f31a3c3418333063a259a279c4f90d0a15d42bd868709e61a7a2bdc39907ad15d61e4868706321a0a2b8c1bb08910b46168869d04c6191a18cc49105820c644bc842d099613741bd83570bba15d218cc3010b2e16742c085710af60e8418c814b06b519f6104820b038a06422ccc58107660e6a2a2c54500950856025854504290b46168869c89f31a6c1e583c714910b4634d897f05a20e2c27284e109961a8424784bf085a107c342868312f216642e084f904fe0a0c33e8a05838e25f24f0c0df0a52143a20fc4cf070e1382168c2d113c2281434e42d192fe1a6c16883c707921a14350868313d60b0420f869c877b12041de84ee85a31a6c1688a498d421a1c4f588b78b7e17762c085ac85a325fc34d85df0bba0f2c34182d101ca1a1416088b71121291e0358976916f0a2c2cd8949053a05440a68165107622dc522c06b011128ee2658502940b28144bf441f8b86107c2e0459b8442087c02f441f8b3615dc20f8357085a0dec272497f8d3a28ec347869b0d06278452186a112fe27aa521c49f13852786341869b0d0a0b444f0497f8b8a14344bf4a41876e261a51fc28b147b127c2844a3b8d1e1a6c3418a390d420f544f585c50a1a1a744bfc4cf09c20dec4bf4a39933e) (ReplayFast.packedGroup 6 0x17c40114363897e0d8a4fac0bf14911c1e0218af08def1c1c4cd86f693a70a044e942cf85d60b3a378c28b13e9112e2048407089516e62dc81568dd71bc44cd86ea970b06d40bf4b83911205144194b8187a62542591c4eb16452dfe4188887028a23424fcc03913f12df608983a0930711fc4c14b7b825a0922553c47f154d2de607b81570b7209621ccc0b901d20e625bbc3bf02c210025bac37d0dad2dce24b85028a0b127c2824b7186ca0dda5b7c43b096d2db617682ce9663133c2714b1b844a2cc2038c07116352dae035811c96d30c4c44a4b6791a605045b2c06710652b8617c8ae096c721140a2889a93f306544fc4b6181ca03842678a6296bf247c42c834f1231236e46d88e1069e214213dc23504f52d7617f858a969308645a44b5b85ee0cd2284c50908b6260258acb1504d12d5602d8b5496b306c414f4b57850209b2240c48d0d9900ce240803294870f345214b5580aa0cda5a9c1a515392a6e1e58a9a872311d41c84b51864612a2213c2bb084d129624584a4969f075c54e49df8926277a54fc31d153d27be17f83b713dd2d361e1847c969706f423b858a94b3296427e46d181ba1b425a4c1c103c92d1e0b0829883c3058414d41dd83ba07842394b4582c20a7a5a1c29f03e60a625a0c0c1162d1b0652986c089ab12641d640e381fa038a24ec49d09a92cee0088b3a892b03240734433892a10ca59fc469040d0b26164842a967b0bc419d4b3b809e03624d9c11b079d0ef60db89b282f708640bd431585fa12941de83148cf30a1433c4b39893215cc10181af0cf910ce23d843282f707040bd4b378246253a4c5c1bd13152cd60de89df85fa277a1bccacb06f1279e11189e688fb11f42774433886612c2599c46b03d12cc623f81e8965f035c1244a6780ce04ca334c6c3063e1bba32ac669063e19521cec11314ce0e72596c94112760d3c42e4b2b85e60e5a594c2ef06e128564708841028a225a15cc2f10571070e08981c2851b0a3450243b5876a285220dc2f3057100ce0198031083528e608d81c7147110962668424964f0104021842a941f007c0108a0e861f0c7c1874b258922162a591c33f09912c86246831f094905e61178178963f030406c4b0f85e60aca0e1c3b90b7905e60e1817895d32c3c08e46858d0a2ba44f54b1d803e047258dc0cd02392c66055807e93bf11e42c549d5824a08fc0f14391891a277a0e6c1c70721072e0e581cd13a9288e09e80ab14452c5e08480d88593010c1648022962b01741c943fd872627441fe4b13948a080a588c10301c50ab6156834892ef08144bb820c86c70d8c4e28378961f006c1a443ad844a11fc25a43a99546039407e8242868f0efc1d48ab107560eb41a3830500450ea61a28303075105e60bc8170961b132c2824a03865e280a306c4410c1908ee083823a951b03cc546432d81f20cb222cc47508b12c160798ace8317066c0c54afb82062c120c0c1b503012b5e0868ad695b303f456c4a6f87f616ba0bac19502e925e62488978895f11ec2574087811a021a4ddc1b114dd0d9e01a836685d30ba44dd49b1806226c2118c23115f5260e10e898293c7132c4f14b0b85f60e5a584c4bd075d27de0db89f6884f12742134b07836205f2227c2f9095a06e42274b0586d2038a581c2f7072526464c8817e84030724100806e9603029c5224a7385ea29ca0c0c4130301144e07d851295ff128419b433d85a60cf257ec4cf06f12656056807e80e706e44ca407180e601c42394afb845e008a1b7c0a706690c3e17e830e859b102c20484c309760dbc105c2eb0599080e105846b04052be61d683af067e0f5257bc40b080e0ad257ac0a3148925ee111897a8afb14542be8380819b033c0664af380560b7428a4af185da017a577c4d901852bb6250833295d7029c0444ae985ea0aca0f6c2fb15d1078e0f1846303d914c606f853105892ba608681fc8c130f84304815695cf043c26d82fb07250a9615282e905652b96179838e95c7127c2d1891304092b860dd805e95bf0a2c1ea4add8146022256dc43b08f612c2165c2ed05952b6605f80e295af0bdc1fd8394801b0034008805e8017002c007805e8b5f0bdc2d742a7854e0ad256ac1bb089508ee06c823b0991169e0cf802901ee02742d34ad186ca2b4253dc2f514f523be0d488ee95a701640724ad18206296a0fec02d0152017a0f8c1f103fa11ca567c0bb01a52b36081836501c51506025855504b106362a0818c9597031c4e2498980ae26220bbc19502d205da279c2e909e52656059899495930be419b4ac780d616ea562c74101ea1df2504c0f301a51f462bf85848f7b101c33647bb8f761ef416e87d083430684504878c958703e4078874695830254032807894eb101c2068a74957f04241cb41a18342066c3c347bb85ca0b843dd49f982d227e23d3c095013a1c823cbc23f0f891e463c887a7032e1e5a3c8c1a503361e4255bc2ed156d1f16203840d0f892af625d84c30812102c16683749577101c20681b503012ae63df834f0fb52ade204840b06c20b3a55ac7db0fa60f843c14ab3849e1d422a2c191040908462a28210937326e410249fb815a0cd23ecc4bb05f227ea3e2c1b303011d763e287d906aa1d72542c2f9095a2a12558c119022e008a1b3c03706ce2052557c45b08c60822556c4831321))) (q (q (ReplayFast.packedGroup 6 0x98c5a24563850e09dc2b18af514ad05d60ba853f0e2f148c069403380661c5a3abc0330f3d1d3e0198b268e0f00cc38344b9806612e2164c0330591072e01981ca868f00cc1a347478066288a3a1c033140508c601982308e8300cc4fb45998066166239dc0331561100e019840280e700cc039473780662aa2399c03315491cc60198a288b3700cc2cd472b806628aa393c03314491c7e01989ae8e3b00cc4504711806627fa2d0c0330b41169601985a48e1f00cc4f94279806609e22ddc0330b751aa601989a8804700cc011405f8066017a347c7fb03aa23c2342ca3302a2052443f45eb807617aa289c03b0a2506260cc818886c7131c1b14601805227e2161caf7058500b601a802c81a703a4069450789a6141a187c475061d17be01982fb037227fa069c0b901a517ae04e8ba08bc723944a88149108911b644c8843028a238a112c2250c3e1a3c30882258c02089418e83bb007a11b2112c2250bdd11b641e804312ca0c4c4af42258bd6089451c82250d1e17d424980150bce178c52985c30d0a2cd42e44237808600fc35442258d1e1864300870f080e17ac0098051046e184c21d846d096e08940be423789d60044009803d007e0c8c4b38895107e0f540a8833f099e25342648287046d1aa619f86a88e1f1a3c2fa46a9899e0dd2300c9850c011a5e021803f067e2bf22f5c3d3008600f434b896112e20edc2f5469787a6010c01e89610bd9185e1b288dc8c13075c5cd46078066265a2eac03315c1174616e802b013a03dc2884341804a023428742c382120bcc1cb838f09b22bbc11d834105650a86012850f0ac20b0c15082b2862b12342bf856f063e0c522b1c2190cae080c4df89c881eb03d404e86088a870df435445318066017c4fb81b909bd138e01980b300e627dc26f446d88f610ec20b43b5806600fc4fe43af81ba224a1abc301138e0ed2048c8ed0fea076448a40338122175404880330ba10b1624584a6854700dc4f0418d83ae23aa05bc89f104221da048ca0d0c2e00cc303404985820d5a023c4a305ca0852016c09315e5001e30182b7000e00b43a8812f02561d6c1a8873e808b0adc158874e805b001c016860302561e0a016c0070c060adc016812102521d041a8877e805b001c30184c3098a03440168091098613140688045000e11b40978b8f075e011c04982a307f61b6c0a58768808f00b439582b7005a04bc1a88738808b001c0248045008e02dc09782b7031a1d1c1a887d68547052c3b2418d856e06341a58748816f180c048c72d0ec1011e15b860302421df41a78740808b103400384071376180c02280470986131401680d1024207e405b40498c0601243be818d0e81012600384c3098a0484068802d00920244395818d0e6d00b6016840d0816150a0c6c34f056d012615b82b10e85001e30182b705621ca404b8711000e1dc4024812d0e85012615b830d0f49001e394808d0c06138c0038ab3052a1d44398876f04a207e43bb400789c61ca40468603000e07d414a8730800f138c38787ad0e221c341678603008a012402382b70d2e0a543be876f0f021de41518355058a14c42b1800703191a5e2718603052a1d42271c70f0e22180c38e84bb0f5a138c20386968e3b2acc3b9871d0ebe093c3cc471d95660a4c3ab470d8976130c38683748e1f1c3c39447118e5202643e98a6f0e211c5e232845d164e12c2388c6030f051c3e04c87d28e1b0bac55e4603812a023c39d87a70e1a180c3878b010f29180e04a873b0e661e9c3d68727011e1c340fa871704161c7c20e8603007a276c3884603880e10243014711812a1cec388873b012a1ccc047870d03f2050c38e473b811e019c39d420b8812102c10547ad85f21efa399c7ad00ce1cca5d0c2d70a292e7e16d8514973b086453847af8f461e4a3c6c1a5033a068c3c687970f5d1eb604d80950e311d6607c80eb0eb11e5609f87108f2700ec01c87948eaf1e4c3ab87ac816f1ddc3b681f50ede05a405b87410ea20944545851f01a51efe20384090f7d144e16c85128f7f12b450e42b7856e1efa5c4c7e517121f4a532c45d09dd150e01e8a64831303b4127818904b6150c2a942cf8812102c1674b9b80ca025c03c418b80c601e2004c18b083a00241624b998072066c2884b95898a090c53a41898332093c0c44733811e026c399472d972a04fc0a0872c972f00f4020820c8eaf09443ab460d88ca117425a80b10c192b1e25d840708122b1c26f4ab3881210340d581908ee72acc3b94b958ea2052c3984ab395661dba3c0c7790ede10743c047a388121034489457d86aa15f23a1c7430f45112e0dd844a970f101c2068b8695731dc40e98774856f101c20582b68e9f2ae43a5472f8e9e1cbc0a28760972712ec2704227895a0a7a018c407081a00c40d8822702fd2e461d183d297171314121479f881a102c5c547438e860d3c3cf4b8f88ba04bc2774b8d8f1e1ea40ea872897172ac44f44af785e62bda5c4c4a30f512e1e0d8817e958f138417d8a1c93b7031c563496b85ee0cea225c2f9089511ae231846b0961141e1e585068b57238c4b583e112c915b61ef83dd12c50e462d5856d091a0e4450b820f13b5140e2658502964f1104221805e92c3259c4b0831310892bc626783968853133421a84289493126c2688b268be728b447345f18be6) (ReplayFast.packedGroup 6 0x176c19185d88d7f06b40b745d18076174235ac4a1064e1952356c01b16391a9e0f187190f3a18d43c445bb80ba09a2068c0d10b751a662058a0e8d270bdc541468f90320514437409d813a0b94503468b80560274345468d893e19f2345c2dd140d0d061a0851d010d191620e8644835701040d5805e8cf719ec4574685931e12fc5264681905e22bc0a588848cf7233409f88848ce31a1441b88d7028a22320e2c463038a07044c843738132023441f42e7834e0b9a05bc0b70d0a0dca326c09d0c99002e005811c831720040c5883e80c70c2403c80631071199e18489188a3f147c28e831f010d198e0d881b704911986005807e80130b6c004465f914e20a40a5887e8cb720fc0a288948c9b023c41f45978b2e21422bcc2f10af1057e0de882082b7056c0af805e87bf0f7c48e4647905e23340a288848af302b42bc4643849e1502243c8bb0c86237a239c29f021a11ca207c40f090d01be0e4806f040d190e09f88948c830514438463382de268412346318af604ca011c0410045174601a881083ab07540b245bd802e01fa2dcc0b901bd169644e8145108d008e118802302d6091a2cbc849028a20222bcc00b1329158601d8b9e85cf0b9c4de433b89420cea2acc5210ba1039e1b580e689cf03fc26bc0d501c113360818394895b0434572447382ba017a224c4e909d60f420efc1df1631111e47f81971221108623983a700e10ebe38382fb0bb90e760cf825c87230fac34e437390da227c0a28816816f02dc0a78143029a202a05bc0b7028204fc4064371825a26121afc35f06e2200c18387fe86e30c24185895686bf2554400830d12c90d761578230812302443f8868e8673098c14c42ef876e0e7214ec8eb065e0cc42d2860704520a72164c10b01621752155c1c1080e120c23940098a2e158400442a7815a0bc419a4273816612b456441dd83ee0bd420989b1054e0772117c10d071d05be0b7819083730f8445d418d91a224c41f0892e8313104c54c4171885a2a52066c041035e017a016c98d005901d649d82b9127d00b6016848513360592016c075005a266c330402d805a09dc03a899b0c9a06f403a89850766266c2ac8642805b26640b88111072226141d9802d09f6275c2de402d84e600b403a898108ba116c4cd84e7019a19c20b8c02d06f601d41c88985076613c432f8663064e059c4cf866682cf0ce44e540cd899628ec06683cf023a191c1ae40e3837a09b2016c99f13320f4c4cc802c816b111c05a81d303b21fca05ac18d0fdd00b64c2812313360624021898108ba139c016826716c213c41998075090a09940c289850722118c472816701c6133c40e82ab06e6181c21084c7025205c4398806b016a0a3c32a894a81c713c403a80e28313260422e84e7005a099c5b088e506e213c4199807501c6059e544896681c70ccc32a8641075e196a016c07513362614278848509c2139426584cf099a2a641e1812702462a5c14c829f03e607e450e82ef05f227741e88631005a2a2432a402d904e213c46288d9119e024c016407584c62604231846108b6266c4c284f1078603540718241152609241178a4d0b2e137c09380d7025a04c41c7829f168606e450e844905921aa4052807481c7098c06a898d130a0f0c4cd8485136219ec1218127025a1bf40b380e309be139426584cf15f60f4451a8188845b16e412e418990fa23240c488ce81c7266c242898504c619ec121812d0dfa008414f81b1136203544c6898108ba116c27884e701c6135c17d834906be1122071c263130a12144cd867b048604b414f842d0532049c4c6822d01aa0f0c1c883b3149e297453080e303f20f4431986e30d9e1b742bc86be8c6718cc35a8a590d4d19ee25f822f170a137a31fc2830d25189614286248c6b07640b24581915e22ec25188c2872309fc4c0846308b6266c4c28485072218d41318297053206c4096817f02da090a1c8c4f11336260422d827f161a1604142839105a1160613986b505021a621c8c63f13362604231845b04fe19ec1428a410b020e44340463f930a260422d827f161a263439b868b050a18fa345c2730d160a04356467b84fe26141e1898108b62c344cd867b04e60a14346467b8cf61a4e34982810d6120762678b2909b918c6483892d11ea18c4449467b850a0a0c33d474f88c6116c5cb473784c62dec14c463591de061410f8204805b0b740cf80f304ba154c579802d14fa00ec40846338226229443981451039016602e8059071d18c60b481888c5f0bfc1db839e82cb05943194343845e05fa0b2c6310c6a13c4317848b131a0d0a0b1c16502c61cdc3a7838907f612e239bc16502c61cdc3a7832f155523ae198832f0c0e1394256829c8c53098c5a34343868618a21e5c3cb1385238e0d18a068c63267c318458f824623321cdc58f0b0908b6116898f0736228609389848dfb05fc12f8b5884e7266c45082730df922864c2899b04e619c4116839b024e263a34ec05b0d3921de05d8a8c907b02e45044821858211623dfc4070991011e0d280468f4f042457247a5838e0a1c1044435899a10d426f479f85d60dba27dc5c509f51e560ae81590e9d1e06267838314351dfe26584e08ef302b419b477789962dca2bcc979139e26da247c48f058215e21acc0dd06b213fa3b9c0c3162d1d9626d829e8ec3)) (q (ReplayFast.packedGroup 6 0x1f640dd857106621d0c1da82df807a1cb2077c7c3056d001e25d84e1008a001c0938404800f1dbc02283d904c61e5c16f8409081a00bc00380ef12261e1c3bd87590e320a3c3a98147027e1d8a3a9c753032a1d523bdc2b70056281c3bd83090e251dbe022813108091d663b681950edd1c6615b802b140e067438c83090f4103be3ac80ee8e6b00ec01a873485bf0adc16e82df0f951dd65618ac48e4b0adc3e683090e491d463b687750c6a1c4a077c77d01de1d423c3c039006e1d520cec19d032e1e1a464cb8d02c9111e232845d088d2316232845d0962112c25a489d955e2ce22b2c4970ac921f625785649047174412688c4899b03b407b887e888f0d942664149913a111a0a1c87d0292050c40f44cd90461332426c84d11920a8a0dcc1b9117917ce48185f3111923664a1894107b624fa2ddc05b0b75159625b856509691f0e16a82df0f85235637182688ac3066c2b048cf833e069c47d4861804e00ac43048c99252231612888fe918720641d287ec909b03b4426446388c6282a3ebc4c706e91d263a4834f0fad213612682a28d6b03cc07b884c8d530e1c1c2805e8cab1aa41ba44578caa0f6435a8456917f043c1c748a785f612f2452c70f052d109e213835a8203040454748a3897e138218ac475062922861118ada913f181c14f4341806a0d0225ec4bd09bd116e22d89168d0f009c3438b04913b06640d188fc9127224c49743a59032023441440cf819e0e92356c69b0d5a08c20dcc1b9114d226e15581c11371224e400891d10ca24fc44588ba8957068c54e41b5836a06120f8ca21095607c228cc1d70a321822445cb0514da1822066c2f5019921f64538829029e235a43dc37d0cb921d64a88147113521ce1118a54906b20d4445814511a91ac606b84410e1d15ce23d843b0ae519e601686ea8c7f18fc33c86b08d7321cc35c82d090e70a1416842e781f60b9a438c0ad00fd21be0e3828712f521b614182850cfd16ae3f087db07ba1e0a2b6c56d0b55213e1ea83aa904f069428a456d8ada23841ed88de904b1e3c0bb87988e430adc18683070e41208e17d82f7096520860848b2a903b0bdc1b7481785f60bdc25b47c7856e0b8416a87c68d2f0e8c34b4737807a1cda401c24d10b510ae0fd81f308551f063e08803029a053c40a4803903e054443a47c1906e22340a588b48e6329942afc55f0fc11cbe5b188e48c83253c44c85b9829a22fa2d4c94f11320544421455f8eae1b6a1cec0f30739140e140898a8a0303a42dc42a1811a0a82271c2f709c5011e04f80468907232c44181451059116e320894c887f1b6c3f0440f887e137a1cac3510673256439889188597259c4ba8922858b272c2d482c4855b116c231820484e306c40c2426f89162a44254424588ee05920c2c343030908f656b835e847704943c4421b84c60a7a08cc16106ed01c60388a3e8183067c0cc88e8813b03c407b885a80e302743e08125013a1f04084807109420e541c982f3024e0d7a038c09d0f8204943e0809d0182042406c84cb024e13a419c850100e22bdc55b821b0a060d7408c421b80e21f0404e8af7024e0f3c1f7835e80e302743e080c10212036413187c1013a13a4265833904760fbc1e480710a02030408480d91142049c25084df04360904263826f081e0d7a10dc0c1047a06d42648245055a0e94208827080e31f04250807103d615143cb8ac680e3027419c87c10182042406c84a104c613a4265823b07120f2428080c10212137c2af8071074a1ab424184c90596200c0f1821b0856287211dc0c10e5e26cc1d2823a86731f0404e80c10212036408f833890272e0c469426f899209bc0384803847a06d453c47c18f82019c145880307e2205a401c99f06ed16962d288e68f831f0440984a1133e0e5404e880302460bcc1af481b910a051c48b47c187d20fc409e468b856e281c34582d50f81206604780950fcd0e961d28ae8902f02745688670902702741e783a30279196e32d88de902312b41af480f8522137a3cec8d110fe093c465468d8b461a32398c4a312a91cbe1bb8109071e0bec26f472d8e5a1cba347c0eb01ee221a32fc89d110a128c44a46418946254a2f9c251049e24a22e8c88d1106092c443409d8942267c1ca837707b20fc41f481370272042456c806713a20e4c2e882fb05e61e7405b86410d1e0a3c0f9802b115617cc5bf865f03360272320c731101e0504320480f903604fc409409d81ee0272406c12b06bd202e41f88bb02962252298c0ab0a61201e37e8581027e121c33d84a311391ffe3fa8807094620023f7c7ff10b11e7637e87ef0f3a128c516480387e229fa1cac2f707de1a741ca47ff90d6128c43247f3828220da3f8c9651242128c4b9468f90461a3c0a0813f101d1fbe37e8581028220fa3ceca2f0b011e2632f8789103e051443a4789828204fc40a4737814a14c2398c87b104a052c45146fd934e233203fc06900fd04663ab83a702310d261d183c4848b030c11e817f099200841a4416f934205bc122434384860d0c12440d1898a130c06842318462090a1aec053009e0e3a08cc119074a0d7426445d1806e1742134c10f04d11b8e02e8a868dbb03dc4de421b843606aa0f5c45d08de07aa2a2c45d08de07a2230c46112f9003622d8b3280170034005406d8112006403685448d9f) (ReplayFast.packedGroup 6 0xbf4187831f0ace15ac18b4183851e13920bcc47b0965050e4ee86708263020432b4023804605e2085c1a50421041e13f814281df058c14e40d1892a0ea203dc077074900c602d8030808b03ec35a4035806a0a82018c05d075d00ae0cf8876800f001c03d803114ca0344018875700561b6a019c0970a3100ae0b0802b000e01ea015c045020e03bc068810b08ba1194258803305ee1c3c0848b95156600aa085c2f7056e0c343bc8728808b0114083c0d102160ada077c2b7034203463f08031800e00c403dc4070c1500ae15b802b0f061f943cc88250c06079c170853d173100c601887e2808b001c203840900f61112018c031000e1314022812d052a090c3de40458062011410c8b86808b03441678b8b00890346018835d051e034452f8b8681a3001c2628204808b001c3de403381660bdc3a04031806604b401981eb000e0adc158846f08ba103409881e900622afc02e82fb1322041a018c29f006604c409382410062082c077871308de11740f482b70056101c3cb87af008a1a9c3c681d503a6034425082170b6e151c07c8a010ece182439140d183d60cca03dc44b044d0116237845d03ca101c21f4033808a07ac00384bb08ca130c26284c108ba01ec091812f0066111c395881d096900ce237845d025e07a400384070812111408384c5080e1034019818280f70a7c16f804503d6001c10681b30a8a01ec0948b7101a1083622e846f03ca083422e846509620d2c3498b888697001c37b42df808a001c203840905f62b5414f4241800e10242038445118a119422e82270969081612387bc83d70f0c00384070df500ce0d982428063001c232840708ba102425a844517121bda003c03103d60134019800707f62d6a0f5c20508ba13bc12081eb0e42081439241eb840a00c401e803f000e04844f486db03d5090610282b70066001c1f887df060e1f3a102c0310976119423782050482137c3d685b28483001c097829508ba00c4028846f080e10340f4817f0419081622e8981006613140038205006204b412082430bad07ae3b4875b02961ce2085c3070fa500c60f58007006212ec16f810d09c6042c00382df021a00c41fc80b1097611744c084df0c1a25aa16fcb930217001c01880b102160bdc303410b800e042c01880b10baa287a018c0310e62001c01984bb040a17bc26f8241852a001a102c007025e0814232845d096a04b409784c50486048c1fb845711250816237845d03d2136c0d9820c806712ec01984e083d7117427780310abd06861a587da8067001c14a800708ca11bc14887a3040900c60b0800785be101c20681a1098a001c12089bb08de2b1c58d8b86800f00c42e580070b9e0b7c25d81a109be1eb418e87d2800f00c400385cb0812174c02183830f921732018c2df0976068426f800705f62b1c0f5803100661cc2018c4c504860904084803080670b7c53a81eb0976068426f87ad08ba26040038409081a102c1c5838702120f145b6873b00650e2e16f84bb0342137c00382fb0e1e2b1a0f5c2df0976068426f800705f62b1c1c5870e8343098c22e898103420ed40f58b3b0abd07ae00381a10f2e043c16f84bb07060e2439b8ad903d6049439643b583420d763cb82cf826207ae0f5820c8343098c0d042cd876a0a3c33841a183420b7c2b88746841b101c3da87290c6a1e3a0d0c57108ba001c4c082df036e043c0d082f701660fd445f86610ab106862b882df14ea1174003898109b61e8c14781a1041a0b3c166855906ba16aa166c603000e136c15b82b10f7600ac204840b07b20e0c5b687af0d160b3407588dd0e7d0836232846f14e208322b8c21905bd15661e285ab0d2e04ca16fc0070976119422e857105be12c426f87970bee156417b8a83020d17de2b884bb05be137c00382b70056102420583d907062db43e387af0f461e443c18603140e03ac56c875e8ae315c400382df08ba1194258855905ee1de409e457185be001c25d84df0ab20bdc22e8465096211bc1fa8a830ae1074e0e981d70e2916ae206840b078a1cec099457183d206cc083455985be2e24232845d096a260420386f885bf1d9400342cd856e00ac30180f1140d079e07880f70e8900ce01982b70f061f4c3c7874b0ed61ec40cf85591609041e237845d03ce101c46440338e6a07d43c94007972600cc08382cd05be001c09c443f8eda2ae40b242df806617dc09881070976137416f843f0baa02fc053872c85bf00fc16f443f8baa029c39342cf83d6101c3a840078066001c22e813113d213bc21f4033806616ac00385fc806700cc3c141d5880e1c6c0ea878a833b014c02683348067101c25d84dd081217dc3ec857109421eb4301803302521dd415b802b08de117420681e9170a1ea413387a30f3206744d280390e1a0b3c0778214806717dc003813300661eb450f4033815a11bc13187c504ca099c22e81e50cc2014c01983328e27180c3b880970e2517f615b84070bfa1d5c22e84ef0db61d2238cc263005a19aa2fbc007005a098c55a866a83670adc158845d081a06cc4c8400797261c640038107059b098c58f4007859a04f400384bb09ba1eb422e871908de21c40f2826315750b3600384bb080e10241f584dd0fb206ec2b8833104160b341da875d0c0e101c2fb4719897613840038045020e12ec203840909ba)))) (q (q (q (ReplayFast.packedGroup 6 0x134028805301e101ee020882d007e2054027804d00a2014c03d880901ca206404d801f01de20ac078c175039e1982077c00f03bd039601f881500f6202406985230a36148401380eb02aa0014418804310760104416804f009a0054028805306ce158442380ef105608e4078851114f620e4072850b011620fc33083090fcd0396020882d032e007c0028831008620ec009805102fe26ec0e787e700c6039422784db108103c6021883b002a0b5453d883881df00fc40a807b1012034c291853f008205dc416407b807e205407580051062010c41d8041105a0054029823f105601ec05e87e703b2180416a82b3107102f601f8155047501ee0aa8819024a0ada002c041007e205414e8149000a03bc4044005807e2054002812b024a056c41440058fce0094021883b002a001403d80bd05b60b54423883914f603c441540bd808200fc14e882d0332205407683670a8100160a48041007e0a7440a80ed023e207c05e80df0a5e1554002814d003e0a4c41b415b827e207a0a4c03f102a010c41d804f00a60d4c1aa8841108a052401f881500820a74416819901da056c2a9825a82b7010c41d883f05ae010401f829d0b8e20544228355108220b40cc80ed06ce17ac28a882907e2176c19285d882930fbc1c740f1808220b40ca803f102a03b414e81770a7a153c12c40ef87321402072c19301ca065c418801f05f202cc16640e585b220a4078807b004a0d9c0cc85110a7a0d3c41c8a7302ee20aa045c34f06a22104421810f09b60fd4585406b848612fc2ee816e803f022c03588cd003e221407288af0d020534051891712462794077812d01eb0a2c57c83d281df216403588cd003e039444288af029a245c1488911017a03d40778a8c81eb01ac466801f01ca1a0444288af029a245c1488911049e05aa077c06b119a007c0728681110a22bc0a68917052203ba072c06b119a04843fa80e5124203d4185891c81eb01ac466808b01ea16bc48f40f580d6233408f885901ca0d3449040e580d6163a060c01915c5007e4fa801f123a030417b82f116bd030600f891d016203fc01f805f01822b4c1b28922818303044fa8b5e818303fc4e682b2803f03944fa885902aa165448880cd115e2c14295892306ca247c293855d06d6246c16c835301e60e041ed8921007600fc07f80e1003e005c11885230a36057409787f50132019403c86870612073c060891881cb033445780ff01c2005c48b815d029e022441740cd81fe269205fc1e3001a118444d408b82c22334035c155017e19ec3238b01123a01ac490815b06161fd2035c0bf110a055433d86471246049c42c881b03062c0448e80e500d6022c01b80cd01ea24940c085150e2d03d605f888502aa19ec3238923024e216405c8149160224740c480f5123d062608783e909b62c2a0c0c19b02d707fc47e415b817e055403386468293055405f867b0306056c4888155017e19ec3238183110a248c580891d01ca01ac045803d006e033403383df0fea248409383a310b21ab441e852314fa14544768149034e05ac49281810ccd060e013802510b204943fa415b817e221449181550c8e19ec035808b019a2c0448e80e5006e206c50380ef83fe0522072c2e305ae0b7448f891b1232032e1b084f2817f248c05f81550aea0a7a064c3eb05e20dba05fc0c7115e050441780bf0196032400b801f01de1eac044805700aa03941b68b5f0f7e0ad2077c6171245022e0458088819b03ac078888513ea2162060c0ef0312033406040ef8332069c46788ef121d018e1b9818b06e6018a05bc3e90385002e2d884410016110c0ad800b15360e0c05b8183080902de005838301dd002e3c083830482002c1f5847d0c1d002e1c18161080a0ecc54d8781046e184421c800b04fe17e44c389d70b8a2764302400b8706058411b803f099e010c1ba84c7009e013401e8441088602dc502800a856f00fc3c442a1934205ac4e08424853b20b4127881483cb07944e24273828222ca130c1c307fd094e3ca880e848300fc50c41eb899e07aa113c4751641085e4fa878884230e141c388a4841b0a54338420b8b8229aa0e1c11503060a2c111829a8307070c1e1870b0416060c08a420b878619dc0e1c3c3022a070c439886d116d070e1e183bf0dce04540c183c30c9204541e183b3038621cc2c3865083870efc1e186648307083420182630d0a086c358873281df03bc198832f0306227a08ac11503860f0c1df899f0dcd070e08a83c3133e1a842d6858913e20a2c52f86bb0d46140c31c411587860efc0e186e707860efc0e181150dd21aac10585c10506084452e866484231a242a586d104a6095c27286e10cca10f410d868501ae166a105c6c10d11070e1e1820b0422074c35b82d108aa070a108c20b07861af438586a5038616244f885030c7629a41318676841b098c342821b09ca035c039420b822a082c37b81d38b5a275c2e281d2841704541e1870a822b082c26782770d06295408a84c71146087c110857509ba099c32a420b877e1a0c52a84bf11461374133807307ae256a0c1c273030504061428834800f001c08041f1800e07c2102c007084101be003806e83bb001c0ee4201800e1dca0f5c0071645079e003820083cb001c53140c3800e030a0eac0070991074e24584f68367097c13087428343) (ReplayFast.packedGroup 6 0x209a07cc2f701f222cc00281ab111103e653780f5960203e2069c0d303ba034c07d893f016200144448111029605344a2883312720fcc09689e501e903ee069812d128603ec18587fa80ab07e40ff8055003d078e096880c83bb047c45941ab8296078a07fc121116503ee09580d281f3001440940d3800a222446980d3000a049c4a181250ff6204c580830b127d034e09f88b28193026c4694055832e2402026c939052e24f40db815b0cc606ac34f8927128e24041258644800b251430b800480770c24256893a800b00143db803b009a1fec0468099012e20cc49f891507e60892026c005025e04ac42e8941069a250a01dc941000a00ec3fd812b000a04bc4a1834d10b900ee01d893d06d62b642798b2c80770324459802500aa249c4a080fb00760b6402685150a4627d4567885c809b0154493800501fe068c0d3804b122a251c059804d127d015600282911272015441980c9029e22ca064c0cd000902ce184893a80ab001456e80170ae9001600289dd000a2b6446988b30282299c419404b924e067c02a400591a6026c1b2836b06da250449e803b05b227d442e8027042a249c00287fb0096034c1a689151286249c42e8027007625044698b2d09c21bac08a83eb094204cc49f8a4710660c4c19685a700ab0774478404b92820b6401d88d301f20f64513804b11a625041ee8943144e01540648b2c8097249c42e8027150a02cc4a381a7009615245968b3d094210c2002c21513ea0d944a088d306da00141ee8067128620cc0948272800b21744a0834d1286138400286ea842b08542bd88b2842b2d9c4fa8630813702540478b650ff5015641988d3124e007c0a08813128a22cc0638acd128200941b381a311a603dc04d89a501ce016c02a893d05b208e410a83d90676289a130c24f04b707fc48041dd924e1edc0cc81a3034e240448a81dd128d078e1b7883282e7250c0b983f1002a04844c281e301220eec316425390ba249c53e871684830bb41f88361045d08fe09188b284770c4c57a8832847300ec16c80d2807b06c401e423785ee0fec117423195e20e3a115c2f714ed08a60748027006e0b642be422583e20cca0cec4cf04c60674270421d89161202108c7eb0fce05143f641fd89da266c016866c82f310ec0bc41ed87da00120f2c3cf147d02160428b52829306741c2838709b6003c3fc814883bf2a9c17c83ac83970c741f340c3818603620c5c163096e10141158229007d02de231818b08d5001600280b68387001413041b3800a094a0cec0050421066e00281b2832b00140e14115800a04520c5c0050591062600286a8830700141de4181800a14c20bfc00508e5058e002816282eb00143ca415b800a17ba0a4c0050971047600281ca820300141a340f1800a1d0a039c00503f9017e00281ec80a700142cc4051800a1cea026c00500e5010e002859a8083001438f403f800a1c7201ec0050e21005600285a08027001413c4011800a017a007c607000b01040268005001e184c2f38043002217d42e481bd02fd003e002803d10de003a002c00509420052007c01302c2010401e803f050e003c08085de801f003c02084f513da0f5a026c999002500461418040801f00fc007803d00260584397400f801e0584009400f802601340028011001e0fbc1e381490d060472021c1c1043a12642d940418082010a026c03d056d010602880408087004c4cc861e8083001400ac04d00a60cda009c19d000b03c4002804102c200440078013002a05d42f8404181e2060400280410bfe185411282890bca184c1e082ef0bf501060218011001e004c00a803d12c217c2002c1810312089401e8005008600fc0ad81230f82202c14886cf031601040c1824f02d5062e19385ec82b700f401f872f0ce21e24143815a831305844cc81750be906060c081890316176406e8a370bd1062e01f828b111906060c48043007a00141458180831309fc3a785050996260430c4183807a0014021803f16d222420c0c94d062625220bfc9df0b8613f2020c03d000a010c0208905062624220bac03d00860c64002803f0cb60514189889081e313c4078861881bf14a428b8a8101bd05ae4978313125503c627880f082b700440078a108293010c01f84bf0fad03c600a8053056610543074051892e292401e805104460a2c33e40ef891a2d42075c139168204f2072c66d133619d2069c0f70136238a05ec1a3034e129a045c8d70fe622d2031c1e506d22372027c37b16610016419804f1052018c0908005106200fc03dc2910f81018e02788290fce018c0968843017a0c3441c4063901202f43f3804f10520014418806303ae0a5400f4063907200fc40a87e701a6148c28d806314de26b2027c01300a201ec027882b02fa21e407287e71676202405e8839000a20c4184883f01162ab2072c03f102a0394077880881cb00fc0aa80bd10721e241a88129108502f600a80530565013e01f881501d6010c41d8041105a013c0288029032a02f441c80e501e220240ba80d3039e148c2bc85eb107d03c601f881501df04940ad40e5808220b403d803f102a1f9c0ec81751676202205ec041105a0654014803f102a03ac021883b06ce0b5405e87e7103207642888175061a280440488431582049c40f40bd81ca02f440440e5808220b401f8815009e)) (q (ReplayFast.packedGroup 6 0x2392065c86512aa0d3c4b140c9819a2b2c0e140bf86020b041cd83a081770024287404781d2011a016c02d017613c437b40bb894200b437b89990dd602fc4c68485017502fe4cd81fd005a1aca05ec3bb12c902ee4cd802d0d8a266c1228165037a12344cd802d06ae1b7a037c49900dd02e606b801081672c4c0e6408b820e022a058c1a5032e243a037c1c900de079c10440af80ce080a054c1c103d2117c05f409f93821e9204dc3b90dcd026608a8404812f0ecc1118163053e002e0b1800b04ce099404b80f115ce01d204bc26701e2062a046cb010e5d01265a683e913c60fd41d9837b00160efc04686e90db2261c2c186ff0aee12bc36680490e09023600583f5011a1b4c1118b6e811b0dec1118b6f096e10b421c86f5091e1b1a03ac195080901ce04f8097100101ae1fa83f9022901561a282ae809b0fac112404b851e083201ec48d034100ee0d482a08063015c018402b80560a5a01ac17910f900be14e883080570a6400dc295006a00bc015801b02c21a4434483b7007500ae14a802b009a006c4c686a2807700f414a803509ce0354276802b015e0a4c01d85a9133a291c4f28b08807b0a5401a802b025a090c25f899c8077253c2d4889916d616e201ac02b0036058414986490a1226344bf402b852a00d40fe802b005f0dc401d402b806a00f4017801b02c20a541498679077600ac096811f0c8100ae31e864b05062cdc015403d890a00d601a801b052a1a0c03586a2806b00bc00d8161052a0a4c107822304320b440ac804305a600d4494888d006e03b42f086910d4a189c24589cb08ee170c2bf84a9017a0cac2a040358cfe0a0c352402f805e0a54273402f8432033401e803500360a54149867710da00bc015c8b51252217c01580bb151a23bc0cc8902806b0a4c01a403d852a006c1b8803b133605842428a31007a048c1e083d3009500ae42f892911e600ac45a404b918221a449a802b11f100f60578485019a1a542de813a8077198c01d401b803627d408f8295052600f40fa87c0807b208c2f9403b933612141a14035819a00ea00dc1590086087c025803d015e0a54149892901e6015400d80e509ce223401a883d02de149421b855512a6069c12e401b92521ee421e801b00c60bcc38380350542106202ac04b052a0a4c494821f043201d401e815504e20d0c02a88f300e60e74535854f0b8a148429a8b05107a054a03ac295133600b402ac34301c9013626580550efd012e025804c80e7267c33b406b914612fc02ac15b09bd013614a804d110e094447f81f502a220c2025c2950526093410c8005009a012c34d823304ee1a8458381210c4a22040ec87ea80970a54025899f133a12fc12180e480970a540268219043e09340b0863f0096090c124834302da0a0402a84bf043e0a5414985d103ee064421a815907fa150c44b40558432012c10f829506860924121816d009a093414985d10322056402182c7086e01aa026c0cd0a56139c13b8a3700970a141408652807b00f402582950496216a01ec8570526217c01e80cd1096053c0fa880880970a4c42f403d8526217c4248295100500d601a888c807709d411a8694806b093c481401b887a1392002c01b0192006c0028889006a20cc046814b01fe1fea01acaf5128a019c00d80d30f6e1fec09d8099012e0fb449f82251229006e01a803b007a2364513801b10660014444814b047d00f601d83d9128a0c6c01a894101a62174596834d069e0bc41538943066a01d4058899b069204ca00dc03b07b200d44a0801b05a60b8c1b7893e803700ec01a803d127a013449f8a27006a2504002888906aa2b74033801b0ff602cc15980051112034c42e80b901d2009c01b82f5128e011c48a829503f207d4025884d1271013601a83d901a60dbc1788b2c807b00ec1ec80670ff61e7c49f82a5016500ee01a8941007a24f4069885d000a222402688d31026051c49c81f9003e00ec114404d806a2504069885d069a250c11f803d127a00d44a080d310ba2cb40028889045205340258291127100f601a80d3054a2cb201ac015006a234c04d83d9000a2224069885d01d2009c01b8813028e24e40fc801f0076281c01a88d3000a222409f88b301ea24fc4a282d705ba24f4065893a8077065c12d403582c2005607c8005111200544698813028e251449c803513120d8449e88d3127e001444480d310ba03a401380550bd61c5a01ac0051112234c409813f148a22ca00ac10d01f224fc069885d0076250c1a8893b05e6251400a809f0086245200ac0d310ba00ec4a1835112760bcc1178353021a0e5c07c893f000a222405c80e9004e090449e82d7006a1404151852d002a012a01ac0f9127e090449e82d701a6217401d894306a224ec179822f06a604341188397000a2224026823b02421fec01a88f102e6094a01ac2d705e6001444480d310ba03a40138037007a007c01a8939049a011c49384db128d00d61798291000a2224069885d01d2249c0258261006a20ca026c10d01a6001444488b30276052c0548073001e01344198261124d00ee07c893f000a2224069885d01d2009c01b8123025e22cc3fd814b029a02644a28833127209041498291127a007c49382d70346145401d852d06a609842804015800a2224069885d01d2009c01b801509b6007c4a3809f05ca) (ReplayFast.packedGroup 6 0xf641994047803600e40fc88c306ce07cc110804d099a00040d8828f008e21fc40a87eb11062254012819900b2281c18e834080b30b4c17182e505ba004444b85a5111e042420981b4808f006c01c81f911860d9c0f9822304420134266800103620a3c02380290fda232c41488df05a2051c012851f033220f42a0885105a602e2023c367028a1f9c017882d107e009416881990a820ca45bc40398156006c0fc807f0f1100a60f9879c8003006c000828f005209245a1803913ea1e7201cc0290002006c1478249118e2d0c465804d033e00e412c89f5099900e60b48a8b0a9900a610c810700360004463800505160a3c0ed813f028e09fc1078223039a07cc07282c50f3a10b4272861711c9000610c803900be0004023828703f20134145827f0036083c11181f300b10006014828f0492017c01c804d000a006c0fc8061008627d409282d3000100a61478b2e80030d9c0cf802901ee1444000821080b30d9c0cf80290dba044402c890d0906185c063890b01ce0b644824059828e04fc07b806902ae29ac2df855700b2038c136862108a201ba02cc00500b2193c0ed806f865209ba034c5390a7a05da023c05f009a00e400d822303f20d9c030878913ea04cc09b806905a6010c081811504822a0c02381b880d3067c01486dc80c307e4147801b042e0922023c141008d017e0fc801b11860864326808f00bb088c4ca801700d21e244fa80e1026e0e4442240018a7a28040ec800100f100e6026828f03e623a401c822303f20174415814500c2220402d80fd0206215402f88f7004e031c4ee82e711f223ec1b680e70856107c2da405f80be20aa030c1451102269402fc1411151017604781f910550166002819f04fa156c2a8825c809b0a3c00d88d100ba24d40fc8831028222c4568828f009a1fdc094812501a9013614787b300362344145805907b2017449a8617031a24c41ee8933009a20c40a08b9111610166147801b00b201760fc8b7e80b30a3c00d88d1012a01640ab85370a3a07e41118831010e05044588935018e26940738b5502d5016604e89f50d1d011e03788288077272c37b403791a2238417388e6806700c401540158232267c001c119006e05840188003025e016402f84bd109e04aa001c161002a006c00f8037018600c411b822f05a60bec1798861000624bc49b88b10fee069425180328007007c03981a3007603cc12e854f0aa6148428a8003141100ee00f884b0fde00cc3f44037824605840908237102100c60b085af00ba030c00d809b052200c42d18505097e132c53f86e311aa0bcc346863300c100c602e837704c6043400d801f00ba030c04d829104ae00c410180a304ca00441798861006e04fc14281468063017429584d9021a006c00f80c3013612dc1488257035a011c0ae80110e0e00c401d86bf05e6214c04586b9006d011e0d6823304ee2bd404f403783c625344a9885f006e011a045c45b01160b2c067844903a90186057824680bb0574030810d0122017413283968123062413440618136043400d84b70522098c12f801f020a028c008870705e612740dd80b1055a02bc5a48a710112024403086f7153a1ffa057c2ad038a02bc0f4899100322b720ddc2f30d7e18cc4d089a3025a0d7a082c25f021a006c04d829104060574383849d020a18ca04dc1bb02ba026a118c24b0dd506ce2388b3e835f088c40b821b021a08c40d9414d84c600aa06bc0e901d501be42083e1107d01b60cc80d680af0a2c0368a3d0b4613a41118057113a06bc1f9806f15d61bc415680191225022e2c0814d0cbd01b6282824f147a07b41e4849f161a141c04586f700e203d40ee81f5022622d414081a880af127c2d1805700ba01b434641af893e2c342d184b50aca12dc0d782ac8117141c0b0808a828715ec13d85748117050c045424f897e0a320f1c9291546223208fc22302c2279c0cd829e820b030c0158105070a003a082c82103c5030e0b08377025a047c082802b04c6136406184eb0892094211ec3bb039104ae1e88250823f047c096812b0f4e267c11e411f823e04b4148825307aa093a129c11f02560a4400d83d1003e001449a88c1100a075c03284aa84a308ec4b8424f87560ddc453822e815b02b417b800e81370bec08780108047006400e8022805b00b404d421d805a0872126c02d10d9092e0168b74848b00b443d4243805a19a2120c02d0cd508fe0168348847700b436d4239805a18aa11ac02d0dd908a6016861c844b00b437f4215805a186a106c02d0cb1082601686fa83ff00b431c41fd805a1b2a0fbc02d0dad07d601686ba83e300b437741e7805a19420eec02d0dcd07360168672839300b437941c1805a1a920d5c02d0d5d06a601686a2834f00b438541a1805a1b0a0cbc02d0db1064601686bc831700b436a4179805a1be20b9c02d0d9105be01686cc82db00b43844165805a18ea0adc02d0d6d054601686e4829f00b43804147805a192209fc02d0ced04ee016865c826b00b43324107805a188a07fc02d0c5903ee016863681f300b433740f596022bd420240f1805a189a076c02d0e0503a601683c481af00dc076864281ab24c4499834d10b501be0f8806f15d5034e52d8ad9026901260248194818b0fb41f48114811b0f1c1df80c501920efc0628161078e02345bb40cd90ea))) (q (q (ReplayFast.packedGroup 6 0x3426e843d001d01e601581c100d20c9c1ec8197047a0df41f1838c80d300ac03481c880e700ac0d340698056069c017813e807307dc0ff815f01d900ae02b8aed133e015c01c8a37005601c411889628073267c01c4063847603a44b2405f809201fc02f808f13f5002e576804112990026034800b0025000e04e821b0012018c001859c804700840114041864e01ca015c02b133e1baa015c32700b900961438277004a00ac2bd8a4700950096012803f04ee158c14d81210ffa007c00281d70236048c11c894e804b078403c802b004a010203cc27703da03240b080cc80df0e2426c818101d5010600d80130082087c27681c704d206540588b9d0279010613b822109da049c0c180250b7500fe13f803f053609fc13b81c7148e02ac009803f93da09fc00d84ed0d42058413b815d024202cc05488ef007e0f4c05a403f81e20a140b2401d8946007a00cc01901320f241e3801d02c2101404182f915fe01b406980a708da28543c4834d022e165c06c802f034d00760b0848b085a11d427b85c30afe00fc252401982c202341df801d0202006404480a7080100763978101003a2c4427c403f8636024a01cc1dd007201bc076403983fa122435081f503ba044c23a82ff063e00e424f81f707961bac1dd862f00821614107856f166a0a2c01f813103fd01be17f86a103ea134424d81fd062a16145be4061813a010a02ec07902c201e41e4809d00c201740e1806f0726043c00940798516267c375807900f60f344ee809d07460a6c57a83bb0b5101ee145802b00f20f34551809700f61e2204bc09d016e0a4404b80c115b902de03c809d079a2b7c14d4097852a025a03cc28b00f102c60f080ab005502be1938aed07a6259a055c1430095028e00082ca81231fbc02140098122002452e409f867e0de4550403b894200ea004c1af0011027611180088137047c0044037806e002204cc4a10189025e05b8008812b025c004400b80160022049c4a1013102460ce8008811f077c004408b82920022043c5730011020e2508b548103066c004407f89aa002201ac035001101e62c9800880ef228400440738942090a037c817001101b6250877880d712844b5406982c60022031c175001101863bb800880bf260c004405d9536002202dc4330011016650d800880ab1054004405394260022026c43b0011012624c8008808f11fc004404588f60022021c4b70011010618080ef0fa20e7a01fc323062d00e624880be806f058c024402986060152013c4eb0475005e0a6800104350036267802b09c2103c000800c8027005c14f400980120544014815b002607c44f7802704fe275c27d828b02d9009e014815b004e0a041684027804e00dc0b684d30a0900de004801309ea2e02009c0270dee0e0c52e81cc801b0e140bf40098072004c1d38111006e05b4013817309260f1c0f884eb05a20a1427f85c30b7e15a42ab800902b6038c5ab80fb08a208641dd899302f201dc00682aa802700e401f8289002500fe01b816d004e00e40b9849305a213fc2df85570b8615a40ad8283078e07c401f80e316ae03ec22881bf043201040418333063a22b41098547140201e41dd89928083170c2b7803702da009c01c817309260f1c50b81f0807f00dc0b68027007205cc24982d109fe171428685c10a96170c2b7815b05060f1c0f88a17010205040a58255030e00fc2388469060a06cc0008976807f009c01c83c703e205cc18e803715f20ecc1f24039806e05b4013833f02e6124c168808d050a13fc0f885c30b8215bc2a58039076211c42348333063a22e450b894b0102052c0008a51040d00e601b816d02e6124c16884ff0b8615bc013808d03e21bdc08b8a9f05760d8c0f540379486009e01382d0805f1d840008628804f009c0b6899f0ded009e014815b004e082a014c4ed0399009e168818b0dee05cc2a589d3030e15dc06e8a4b06b6053c0bc82bb0851009613381b70002006c1108a050086010401f84bf05f2137200bc00100550026029811b05120472000c1f900520d9c000802503e60134147801b043227d400b804500121e143cd874d0fba023c0cc8038802f040c4e284d7005d002600081b1051e00944fa8223005207cc026801b002e214442b8867028206644258869134a27741b5836d00b60d4c431842b05b2107c226886b083a00242cf842e802f006c01289f5009a01140148223043207ec0f78017000206c41478185050e0d9c0f98027006e23844858141033222f44b689a513ba0dac1b6805b06a62574215841f089a25bc16d80ba806f009c4fa804506ce0b9c01b8039033222ac486890f13ba0db42088204807300e41bf822c8073009c36e4037804e00dc20988da802f27d404780931186237c4ca80170e8e0384035869c8053000401281b1009a0a3c00d88290e7a08644fa81851012018c420802911860174326402f803a2c1a014c02706ce0b9c42384130845009610c8039003601342668005051e088411181f303f2230c0238059005e00a43f688cb10520b4407880250332074412c806d0a9a147406f8087057a1162017c8c3099a05143f3802f105a00940cc825916f201b42a683d90a2e037c4d5818f057e20ea02cc8c306ce133443f87eb110600940cc872f00b20cf41ec83ef02ae225c29d8513136a224202cc025140e) (ReplayFast.packedGroup 5 0x2340028283000200bc0b0820d027613f42e0854b0026095c2298146801f074c00b8001005e04d2002c025000200bc0f34001800a0f64034802503ea0064141803b0b86003c00080e4801f00640e7848b001e07f200cc02503ea0a0c24581ff08ee06f400c81dd00762d742e14019804a07d41418005011a001c0fb803b0b82152c2bb801f0032006a00fc02503ea0014046803903f9006e0d489d301ba061c2134005802e2bb419380050179005601087d5002e15b41b2865b0026019c09e82c306bd001600b832715da001400a8011890e27d4008401580c60e8c4b34011802a237a002c15902ba006c0978123025a007c40088bb10ca0014032888b169e24bc0c981a5006200444b482f50195005645d81330282019c41f400f863e0bf423a85690ade15fc1888317095202142524001801e00bc000802c801f08ec000c0150002011c04d4001802a023400083b302c2024c0468001003227ac06881610572003c033806d0f120bac092802900460142007c013027a04e407a800e802b0eec00b4003802a000a015c015034d009e00a8224804300541ea401d80aa01dc04e804d00860a9c022805305d2119c267805909be022c1008291026604f406b83a3013d005e11a824102f603fc00a81c9048213b431f86eb0006272c0d5848b0b862cd40d04015946e00ac02e805703c9003e02589d4800300040074007802a001a007c0150025001e0098001021e001c00782f704560e3c1f7809512e1003e0008ae700c1001e000810f15ce2c0c030400195ce005c087822b00020ddc01883e911ba028c0664001821e005c115803115ce001c1f4800f0596000405285e2800f13640878017045600c457380e909d6001c00e82cb047e201a00ec47500e2083c1318719027e0c9c1374017821e005c1c982f3160600c4573835f0042034403385a50cb6012c00e4021821e2c5400bc03104c6005c05680ea802f00cc131826509b22b9c3f88017001e0e24013833908362c3c010803d08be1f5420b830b02fa01f43ff403d8552009434c402795ce00c437e830d060e1ffc050883f0faa001c0a2865e802f2b9c45f802705e6080400b403384c600cc087803100de1c62019c3d9064e262403580bc801f0e240074017872a0242006c07900d200ac00683d9015d003600b806907b200ac0b78aed006600340d34033864e259c2b688df07660e8c45d8487028227d401e82b10195005e00b815506f601a40158191042a08a423a800502de087417e801b0066007c13f81cb0b2216342b7857f0b162d2c2998321153e089c135815303820b6c06d810a802f00ac0398017027d00360ae8225099e)) (q (ReplayFast.packedGroup 3 0xd41044009800a0004004803701c90026072800500020022005c1610009001e000809c800b001400b8007001608c40fb81fd09260d640d4400b800a000c122813b041a051c2498358800f001c07284ed0002027400281fd05fa06a40fa8a530b86017c0ff820908f206f402d8b2501d9001e0008003003a03e2002c001004e021c0154003800200bc0014001800200940064001800a003c4e585c30afe05c40088007001613940004011800a0eec000800b000a003c4e585c30afe2a542168327009e059a005c00b001f00fc126400b800a0f64005829115da01044b38015047e0042005c00507b2002a002c017001e) (ReplayFast.packedGroup 0 0x20014003800b0012000c5a28081008601d417d825f0092)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16107 : (runProg 6 (evenMask 217) (s16107,get4 s16107 0) p16107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h42 h47 h58 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have good : Claims4 f s16107 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6873 u64 64) u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u87 Z1174 87),(R Z2504 u128 128),(R Z4668 u62 62)⟩,⟨⟨Z281,(R (R Z7214 u64 64) u128 128),Z281,Z281⟩,(R u15 Z1565 15),(R u117 Z2784 117),(R (R (R Z5458 u50 50) u91 91) u103 103)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u53 Z1885 53),Z3257,(R Z5864 u62 62)⟩,⟨Z914,(R Z2267 u60 60),Z3735,Z6342⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6937,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 (R u87 Z1216 87) 96),Z2649,(R Z5084 u26 26)⟩,⟨⟨(R u68 Z361 68),Z7299,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1659,Z2859,(R Z5505 u91 91)⟩,⟨⟨(R u78 Z680 78),(R (R Z7684 u64 64) u128 128),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u38 Z2034 38),Z3413,Z6006⟩,⟨(R u4 Z986 4),(R (R (R Z2321 u41 41) u47 47) u61 61),Z3799,Z6470⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7030 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R Z1336 u94 94) u122 122),Z2709,(R (R Z5320 u26 26) u91 91)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1782,(R u121 Z2939 121),(R (R Z5730 u62 62) u103 103)⟩,⟨⟨(R u15 Z707 15),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u121 Z2123 121),Z3498,Z6110⟩,⟨(R u117 (R u87 Z1053 87) 117),(R u78 Z2384 78),Z3883,Z6630⟩⟩,⟨⟨⟨Z175,(R (R Z7151 u64 64) u128 128),Z175,Z175⟩,(R u96 Z1432 96),(R u117 Z2740 117),(R (R Z5391 u26 26) u50 50)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z7482 u64 64) u128 128),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u4 Z1834 4),(R (R Z3101 u122 122) u128 128),(R (R Z5826 u50 50) u62 62)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,Z2220,Z3642,Z6234⟩,⟨Z1115,Z2472,(R (R Z4361 u62 62) u91 91),(R (R Z6698 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6900 u64 64) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u87 Z1179 87),(R u121 (R u117 Z2544 117) 121),(R (R Z4683 u50 50) u60 60)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z7256 u64 64) u94 94) u128 128),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R u96 Z1583 96),(R u53 Z2807 53),(R (R Z5486 u62 62) u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R Z7622 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u38 Z1937 38),(R Z3261 u128 128),(R Z5871 u62 62)⟩,⟨(R Z938 u23 23),Z2285,Z3741,Z6354⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z6945 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u96 Z1226 96),Z2663,(R Z5166 u50 50)⟩,⟨⟨(R u68 Z371 68),(R (R Z7319 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u65 Z1694 65),(R Z2883 u64 64),(R Z5556 u60 60)⟩,⟨⟨(R u78 Z687 78),(R (R Z7704 u64 64) u128 128),(R u78 Z687 78),(R u78 Z687 78)⟩,Z2047,Z3422,(R (R Z6026 u64 64) u128 128)⟩,⟨(R u68 Z999 68),Z2342,Z3826,(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z7052 u64 64) u128 128),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R Z1340 u94 94) u122 122),Z2715,(R (R (R Z5325 u26 26) u62 62) u91 91)⟩,⟨⟨(R u65 Z427 65),(R Z7420 u47 47),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1805,(R (R u121 Z2945 121) u122 122),(R (R Z5748 u62 62) u103 103)⟩,⟨⟨(R u15 Z713 15),(R (R Z7781 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,(R Z2131 u106 106),Z3550,Z6154⟩,⟨(R u117 (R u87 Z1065 87) 117),Z2430,(R Z4184 u62 62),(R (R Z6650 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1444 u91 91),(R u117 Z2744 117),(R Z5399 u26 26)⟩,⟨⟨(R u4 Z548 4),(R (R Z7500 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1848 68),(R u121 (R u117 Z3142 117) 121),(R Z5837 u62 62)⟩,⟨⟨(R u1 Z814 1),(R (R Z7842 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2225,Z3675,Z6278⟩,⟨(R Z1126 u94 94),Z2481,(R Z4520 u103 103),(R (R Z6747 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1203 u23 23) u32 32),Z2599,(R Z4692 u50 50)⟩,⟨⟨(R u4 Z340 4),(R (R Z7277 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u96 Z1638 96),(R u53 Z2818 53),(R (R Z5492 u62 62) u91 91)⟩,⟨⟨Z599,(R (R Z7642 u64 64) u128 128),Z599,Z599⟩,(R u38 Z1948 38),Z3352,Z5966⟩,⟨(R Z967 u91 91),(R Z2291 u106 106),Z3761,Z6402⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u121 Z1271 121),(R (R Z2692 u50 50) u60 60),(R (R Z5180 u50 50) u60 60)⟩,⟨⟨(R u68 Z378 68),(R (R Z7352 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1712,(R Z2907 u128 128),Z5571⟩,⟨⟨(R u78 Z696 78),(R (R Z7726 u64 64) u128 128),(R u78 Z696 78),(R u78 Z696 78)⟩,Z2076,Z3430,Z6042⟩,⟨(R u68 Z1008 68),Z2347,Z3854,(R (R Z6530 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7081 u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1358,(R u53 Z2725 53),(R (R Z5338 u26 26) u62 62)⟩,⟨⟨Z436,(R (R Z7443 u64 64) u128 128),Z436,Z436⟩,(R Z1816 u103 103),(R u121 Z3036 121),(R Z5794 u62 62)⟩,⟨⟨(R u15 Z722 15),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u15 Z722 15),(R u15 Z722 15)⟩,(R u42 Z2154 42),Z3583,Z6174⟩,⟨Z1084,(R Z2450 u79 79),(R (R Z4290 u26 26) u50 50),Z6666⟩⟩,⟨⟨⟨(R u65 Z218 65),Z7182,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1487,(R u117 Z2751 117),(R (R Z5407 u26 26) u50 50)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1857 68),(R (R (R Z3206 u94 94) u122 122) u128 128),(R (R Z5850 u60 60) u62 62)⟩,⟨⟨Z859,(R (R (R Z7850 u47 47) u64 64) u128 128),Z859,Z859⟩,Z2237,Z3686,Z6302⟩,⟨(R u87 Z1158 87),Z2487,(R Z4538 u103 103),(R (R Z6805 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6924,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 (R u87 Z1210 87) 96),(R Z2610 u122 122),(R (R Z4724 u60 60) u62 62)⟩,⟨⟨(R u4 Z347 4),(R (R Z7289 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u117 (R u87 Z2836 87) 117),(R (R Z5498 u50 50) u91 91)⟩,⟨⟨(R u78 Z634 78),(R (R Z7666 u64 64) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,(R Z2003 u47 47),Z3373,Z5982⟩,⟨(R u4 Z978 4),Z2295,Z3787,(R (R Z6446 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1316,Z2697,(R (R Z5190 u60 60) u62 62)⟩,⟨⟨(R u1 Z389 1),(R Z7385 u47 47),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1764 u102 102) u106 106),(R Z2911 u128 128),Z5583⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R (R Z7740 u64 64) u94 94) u128 128),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R (R Z2080 u102 102) u103 103),Z3470,Z6086⟩,⟨(R u68 Z1015 68),(R u42 (R u38 Z2353 38) 42),Z3875,(R (R Z6600 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7117 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1415 u26 26) u32 32),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R (R Z5371 u26 26) u62 62) u103 103)⟩,⟨⟨(R Z490 u106 106),(R Z7465 u47 47),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u4 Z1827 4),Z3088,(R Z5816 u62 62)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z7817 u64 64) u128 128),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,(R (R (R Z2212 u41 41) u47 47) u59 59),Z3596,Z6214⟩,⟨Z1093,Z2454,(R (R Z4328 u91 91) u103 103),(R Z6678 u47 47)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z7194,(R Z249 u14 14),(R Z249 u14 14)⟩,(R Z1498 u94 94),(R u53 (R u38 Z2763 38) 53),(R Z5424 u91 91)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1863 68),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5858 u50 50) u62 62)⟩,⟨Z895,Z2241,Z3721,Z6322⟩,⟨(R u87 Z1163 87),Z2495,(R Z4628 u50 50),(R (R Z6845 u47 47) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6880 u64 64) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u87 Z1176 87),(R Z2505 u128 128),(R Z4674 u50 50)⟩,⟨⟨(R u15 Z290 15),(R (R Z7226 u64 64) u128 128),(R u15 Z290 15),(R u15 Z290 15)⟩,(R u15 Z1569 15),(R u117 Z2786 117),(R (R Z5460 u91 91) u103 103)⟩,⟨⟨(R u68 Z581 68),(R (R Z7604 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u117 Z1914 117),(R Z3258 u128 128),(R (R Z5866 u60 60) u62 62)⟩,⟨Z915,Z2274,Z3737,(R (R Z6346 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6938,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u96 (R u87 Z1217 87) 96),Z2659,(R (R Z5086 u26 26) u62 62)⟩,⟨⟨(R u68 Z365 68),Z7301,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u1 Z1663 1),Z2878,(R (R (R Z5506 u60 60) u62 62) u91 91)⟩,⟨⟨(R u78 Z682 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u78 Z682 78),(R u78 Z682 78)⟩,Z2038,Z3417,Z6010⟩,⟨(R u4 Z987 4),Z2325,Z3803,Z6474⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7033 u64 64) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1337 u94 94) u122 122),Z2710,(R (R (R Z5321 u26 26) u50 50) u91 91)⟩,⟨⟨(R u65 Z421 65),(R (R Z7397 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1787,(R u121 Z2942 121),(R (R Z5736 u62 62) u103 103)⟩,⟨⟨(R u15 Z708 15),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u15 Z708 15),(R u15 Z708 15)⟩,(R u121 Z2125 121),Z3503,Z6122⟩,⟨(R u117 Z1056 117),(R u78 Z2390 78),Z3884,Z6634⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7157 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u96 Z1433 96),(R u117 Z2741 117),(R Z5393 u26 26)⟩,⟨⟨(R Z543 u91 91),(R (R Z7485 u64 64) u128 128),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u4 Z1836 4),(R Z3102 u122 122),(R Z5827 u50 50)⟩,⟨⟨(R u96 Z803 96),(R (R Z7836 u64 64) u128 128),(R u96 Z803 96),(R u96 Z803 96)⟩,Z2221,Z3649,Z6258⟩,⟨(R Z1123 u94 94),(R (R Z2475 u47 47) u64 64),(R (R Z4364 u62 62) u91 91),(R (R (R Z6706 u47 47) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6902,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1180 87),(R u121 (R u117 Z2550 117) 121),(R (R Z4684 u50 50) u60 60)⟩,⟨⟨Z334,(R Z7262 u47 47),Z334,Z334⟩,(R u96 (R u87 Z1588 87) 96),(R u53 Z2808 53),(R Z5487 u91 91)⟩,⟨⟨(R u68 Z589 68),(R (R Z7626 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u38 Z1939 38),Z3263,(R (R Z5872 u60 60) u62 62)⟩,⟨(R Z940 u23 23),Z2287,Z3756,(R Z6362 u94 94)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z6958 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u96 Z1228 96),Z2665,(R Z5170 u62 62)⟩,⟨⟨(R u68 Z372 68),(R (R Z7331 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u65 Z1700 65),Z2901,(R Z5564 u62 62)⟩,⟨⟨(R u78 Z689 78),(R (R Z7717 u64 64) u128 128),(R u78 Z689 78),(R u78 Z689 78)⟩,Z2050,Z3424,Z6030⟩,⟨(R u68 Z1002 68),Z2344,Z3827,(R (R Z6492 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7067 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1346,Z2716,(R (R Z5326 u26 26) u91 91)⟩,⟨⟨(R u65 Z428 65),(R (R Z7422 u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1813 u103 103),(R u121 Z3026 121),(R (R (R Z5750 u60 60) u62 62) u103 103)⟩,⟨⟨(R u15 Z716 15),(R Z7784 u47 47),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u42 Z2147 42),Z3575,(R (R Z6166 u64 64) u128 128)⟩,⟨(R u117 Z1067 117),Z2433,(R (R Z4272 u26 26) u103 103),Z6654⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7172 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1455,(R u117 Z2745 117),(R (R Z5401 u26 26) u62 62)⟩,⟨⟨(R u4 Z551 4),(R Z7509 u47 47),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1851 68),(R u121 (R u117 Z3148 117) 121),(R (R Z5840 u50 50) u60 60)⟩,⟨⟨(R u65 Z840 65),(R (R Z7845 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2233,Z3680,(R (R Z6290 u64 64) u128 128)⟩,⟨(R Z1127 u94 94),Z2482,(R Z4524 u103 103),(R (R Z6763 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6911,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1206 u23 23) u32 32),Z2602,(R Z4716 u62 62)⟩,⟨⟨(R u4 Z341 4),(R Z7280 u47 47),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u96 Z1640 96),(R u53 Z2820 53),(R Z5493 u91 91)⟩,⟨⟨(R u15 Z615 15),(R (R Z7649 u47 47) u94 94),(R u15 Z615 15),(R u15 Z615 15)⟩,Z1984,Z3353,Z5970⟩,⟨Z970,(R Z2292 u106 106),Z3762,Z6406⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u121 Z1279 121),Z2693,(R (R Z5181 u50 50) u62 62)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1760 u102 102) u106 106),Z2908,(R (R Z5574 u50 50) u60 60)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z7729 u64 64) u128 128),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,(R (R Z2077 u102 102) u103 103),Z3460,Z6054⟩,⟨(R u68 Z1010 68),Z2348,Z3861,(R (R Z6532 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7087,(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1364 u25 25) u59 59),(R u53 Z2728 53),(R Z5339 u26 26)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z7452 u64 64) u94 94) u128 128),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,Z1818,(R u121 Z3037 121),(R (R Z5805 u50 50) u62 62)⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z7796 u64 64) u128 128),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,Z2189,Z3585,Z6178⟩,⟨Z1087,(R (R Z2451 u79 79) u103 103),(R Z4296 u26 26),(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z7185 u47 47),(R u65 Z219 65),(R u65 Z219 65)⟩,(R Z1495 u94 94),(R u117 Z2752 117),(R (R Z5413 u26 26) u62 62)⟩,⟨⟨(R u4 Z560 4),(R (R Z7538 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1859 68),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z5852 u62 62)⟩,⟨⟨Z864,(R (R Z7851 u64 64) u128 128),Z864,Z864⟩,Z2238,Z3691,Z6306⟩,⟨(R u87 Z1160 87),Z2489,(R Z4540 u103 103),(R Z6826 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6926,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1211 87),(R Z2611 u122 122),(R Z4729 u62 62)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u117 Z2843 117),(R Z5499 u91 91)⟩,⟨⟨(R u78 Z635 78),(R (R Z7672 u64 64) u128 128),(R u78 Z635 78),(R u78 Z635 78)⟩,Z2030,Z3376,(R Z5990 u94 94)⟩,⟨(R u4 Z980 4),(R (R (R Z2316 u41 41) u47 47) u61 61),Z3789,(R (R Z6448 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7021 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1317,Z2703,(R Z5192 u62 62)⟩,⟨⟨(R u1 Z392 1),(R (R Z7387 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1765,(R u121 Z2936 121),(R (R Z5584 u60 60) u62 62)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R Z2081 u103 103),Z3471,(R (R Z6098 u64 64) u128 128)⟩,⟨(R u68 Z1016 68),(R u42 (R u38 Z2359 38) 42),Z3880,Z6606⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7127 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R Z1419 u32 32) u60 60),(R u117 Z2737 117),(R Z5383 u26 26)⟩,⟨⟨(R u15 Z499 15),(R (R Z7467 u64 64) u128 128),(R u15 Z499 15),(R u15 Z499 15)⟩,(R u4 Z1828 4),Z3098,(R Z5821 u62 62)⟩,⟨⟨(R u78 Z797 78),(R (R Z7822 u64 64) u128 128),(R u78 Z797 78),(R u78 Z797 78)⟩,(R (R (R Z2215 u41 41) u47 47) u59 59),Z3601,Z6218⟩,⟨Z1094,Z2465,(R Z4344 u91 91),(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z7196,(R u78 Z262 78),(R u78 Z262 78)⟩,Z1499,(R u117 Z2780 117),(R (R Z5425 u50 50) u91 91)⟩,⟨⟨(R u4 Z566 4),(R (R Z7566 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1864 68),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R (R Z5860 u50 50) u60 60) u62 62)⟩,⟨Z908,Z2242,Z3722,Z6326⟩,⟨(R u87 Z1164 87),Z2498,Z4636,(R (R (R Z6847 u64 64) u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u87 Z1177 87),(R Z2506 u128 128),(R Z4676 u50 50)⟩,⟨⟨(R u15 Z296 15),(R (R Z7237 u64 64) u128 128),(R u15 Z296 15),(R u15 Z296 15)⟩,(R u15 Z1572 15),(R u117 Z2788 117),(R Z5477 u91 91)⟩,⟨⟨(R u68 Z583 68),(R (R Z7617 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u117 Z1917 117),(R Z3259 u128 128),(R Z5868 u62 62)⟩,⟨Z916,Z2276,Z3738,(R (R Z6348 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6940,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u96 Z1223 96),Z2660,(R Z5087 u26 26)⟩,⟨⟨(R u68 Z366 68),(R Z7304 u47 47),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u65 Z1689 65),(R Z2880 u64 64),(R (R Z5508 u62 62) u91 91)⟩,⟨⟨(R u78 Z683 78),(R (R Z7687 u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,Z2039,Z3418,Z6014⟩,⟨(R u4 Z989 4),Z2334,Z3806,Z6478⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,(R Z1338 u122 122),Z2713,(R (R Z5322 u26 26) u91 91)⟩,⟨⟨(R u65 Z422 65),(R Z7408 u47 47),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1789,(R u121 Z2943 121),(R (R (R Z5740 u50 50) u60 60) u103 103)⟩,⟨⟨(R u15 Z710 15),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R u121 Z2126 121),Z3505,Z6126⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z2395 u102 102) u106 106),Z3885,(R Z6642 u47 47)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7162 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u96 Z1438 96),(R u117 Z2742 117),(R (R Z5395 u26 26) u62 62)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u4 Z1837 4),(R (R Z3104 u122 122) u128 128),(R Z5833 u62 62)⟩,⟨⟨(R u96 Z804 96),(R (R Z7839 u64 64) u128 128),(R u96 Z804 96),(R u96 Z804 96)⟩,Z2222,Z3651,Z6270⟩,⟨(R Z1124 u94 94),(R (R Z2478 u47 47) u64 64),Z4408,(R (R Z6710 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1181 87),(R u121 (R u117 Z2551 117) 121),(R (R Z4686 u50 50) u62 62)⟩,⟨⟨(R u4 Z335 4),(R (R Z7264 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u87 Z1594 87),(R u53 Z2809 53),(R (R Z5488 u50 50) u91 91)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u38 Z1942 38),Z3337,Z5954⟩,⟨Z941,(R Z2289 u106 106),Z3758,Z6394⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z6970 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u121 Z1268 121),Z2666,(R Z5176 u62 62)⟩,⟨⟨(R u68 Z373 68),Z7337,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u65 Z1703 65),Z2904,Z5565⟩,⟨⟨(R u78 Z691 78),(R Z7720 u47 47),(R u78 Z691 78),(R u78 Z691 78)⟩,Z2055,Z3427,Z6034⟩,⟨(R u68 Z1004 68),Z2345,Z3829,Z6498⟩⟩,⟨⟨⟨(R u68 Z160 68),Z7077,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1347,Z2717,(R (R Z5334 u26 26) u50 50)⟩,⟨⟨(R u65 Z430 65),(R (R Z7433 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1814 u103 103),(R u121 Z3027 121),(R (R Z5752 u62 62) u103 103)⟩,⟨⟨(R u15 Z717 15),(R (R Z7786 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,(R u42 Z2149 42),Z3581,(R (R Z6168 u64 64) u128 128)⟩,⟨(R u117 Z1069 117),Z2439,(R Z4280 u26 26),Z6658⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7179,(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R Z1473 u25 25) u61 61),(R u117 Z2747 117),(R (R (R Z5405 u26 26) u50 50) u60 60)⟩,⟨⟨(R u4 Z554 4),(R (R Z7511 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1853 68),(R u121 (R u117 Z3149 117) 121),(R (R Z5841 u50 50) u62 62)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2234,Z3682,Z6294⟩,⟨(R Z1128 u94 94),Z2484,(R Z4528 u103 103),(R (R Z6792 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6916 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1207 u23 23) u32 32),(R Z2607 u122 122),Z4720⟩,⟨⟨(R u4 Z345 4),(R (R Z7282 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u96 Z1649 96),(R u117 Z2833 117),(R (R Z5495 u50 50) u91 91)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u78 Z631 78),(R u78 Z631 78)⟩,(R Z1998 u47 47),Z3355,Z5974⟩,⟨(R u4 Z973 4),Z2293,Z3763,Z6422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7006 u47 47),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u121 Z1280 121),Z2694,(R Z5182 u50 50)⟩,⟨⟨Z384,(R (R Z7369 u64 64) u128 128),Z384,Z384⟩,(R Z1762 u106 106),(R Z2909 u128 128),(R Z5576 u50 50)⟩,⟨⟨(R u78 Z700 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u78 Z700 78),(R u78 Z700 78)⟩,(R (R Z2078 u102 102) u103 103),Z3465,Z6074⟩,⟨(R u68 Z1012 68),(R u42 Z2349 42),Z3866,(R (R (R Z6566 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7094 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1367 u25 25) u59 59),(R u53 Z2729 53),(R (R Z5366 u26 26) u103 103)⟩,⟨⟨(R u78 Z472 78),(R Z7458 u47 47),(R u78 Z472 78),(R u78 Z472 78)⟩,(R u4 Z1822 4),(R u121 Z3039 121),(R Z5812 u62 62)⟩,⟨⟨Z758,(R (R Z7807 u64 64) u128 128),Z758,Z758⟩,Z2198,Z3586,Z6182⟩,⟨Z1088,(R (R Z2452 u79 79) u103 103),(R (R Z4306 u26 26) u62 62),(R (R Z6672 u64 64) u128 128)⟩⟩,⟨⟨⟨Z225,(R (R Z7187 u64 64) u128 128),Z225,Z225⟩,(R Z1496 u94 94),(R u53 (R u38 Z2756 38) 53),(R (R (R Z5415 u26 26) u60 60) u62 62)⟩,⟨⟨(R u4 Z561 4),(R Z7554 u47 47),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1860 68),Z3211,(R (R Z5855 u50 50) u62 62)⟩,⟨⟨(R Z885 u26 26),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z885 u26 26),(R Z885 u26 26)⟩,Z2239,Z3718,(R Z6310 u94 94)⟩,⟨(R u87 Z1161 87),Z2491,(R (R Z4548 u62 62) u103 103),(R (R Z6828 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6929 u47 47),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z1212 87),Z2623,(R Z4731 u62 62)⟩,⟨⟨(R u4 Z352 4),(R (R Z7292 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R u96 Z1657 96) u128 128),(R u117 (R u87 Z2845 87) 117),(R (R Z5503 u60 60) u91 91)⟩,⟨⟨(R Z651 u79 79),(R (R Z7677 u64 64) u128 128),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u38 Z2032 38),Z3382,Z5994⟩,⟨(R u4 Z982 4),(R (R (R Z2318 u41 41) u47 47) u61 61),Z3791,(R Z6454 u94 94)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7023,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1322,Z2706,(R (R Z5313 u26 26) u91 91)⟩,⟨⟨(R u1 Z398 1),(R (R Z7391 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1770,(R u121 Z2937 121),(R Z5586 u62 62)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z7753 u64 64) u94 94) u128 128),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R Z2082 u102 102),Z3489,(R (R Z6100 u64 64) u128 128)⟩,⟨(R u53 Z1032 53),Z2377,Z3881,Z6622⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R (R Z1420 u26 26) u32 32) u60 60),(R u117 Z2738 117),(R (R Z5388 u26 26) u62 62)⟩,⟨⟨(R u15 Z512 15),(R (R Z7473 u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,(R u4 Z1831 4),(R (R Z3099 u122 122) u128 128),(R Z5823 u50 50)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z7826 u64 64) u128 128),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,Z2216,Z3613,(R Z6222 u47 47)⟩,⟨Z1103,Z2467,(R Z4354 u91 91),(R (R Z6688 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z7199 u47 47),(R u78 Z268 78),(R u78 Z268 78)⟩,(R (R (R Z1521 u14 14) u26 26) u32 32),(R u117 Z2781 117),(R Z5427 u91 91)⟩,⟨⟨(R u68 Z574 68),(R (R Z7577 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u53 (R u38 Z1874 38) 53),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z5861 u50 50) u60 60)⟩,⟨Z911,(R u42 Z2243 42),Z3729,Z6330⟩,⟨(R u87 Z1165 87),(R Z2501 u128 128),(R Z4652 u50 50),(R (R Z6855 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6883 u64 64) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u87 Z1178 87),(R u121 (R u117 Z2538 117) 121),(R (R Z4682 u50 50) u60 60)⟩,⟨⟨(R Z304 u23 23),(R (R Z7247 u64 64) u128 128),(R Z304 u23 23),(R Z304 u23 23)⟩,(R u96 (R u87 Z1581 87) 96),(R Z2805 u102 102),(R Z5484 u91 91)⟩,⟨⟨(R u68 Z586 68),(R Z7620 u47 47),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u38 Z1935 38),(R Z3260 u128 128),(R (R Z5869 u60 60) u62 62)⟩,⟨Z917,Z2278,Z3739,Z6350⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6943 u47 47),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1224,Z2662,(R (R Z5100 u62 62) u91 91)⟩,⟨⟨(R u68 Z367 68),(R (R Z7306 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u65 Z1692 65),(R Z2881 u64 64),(R (R Z5536 u50 50) u103 103)⟩,⟨⟨(R u78 Z685 78),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u38 Z2044 38),Z3420,Z6022⟩,⟨(R u4 Z990 4),Z2336,Z3823,Z6486⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z7036 u64 64) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,(R (R Z1339 u94 94) u122 122),Z2714,(R (R Z5323 u26 26) u91 91)⟩,⟨⟨(R u65 Z424 65),(R (R Z7410 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1799,(R u121 Z2944 121),(R (R (R Z5741 u50 50) u62 62) u103 103)⟩,⟨⟨(R u15 Z711 15),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,(R u121 Z2128 121),Z3546,Z6150⟩,⟨(R u117 (R u87 Z1064 87) 117),Z2428,(R Z3914 u91 91),Z6646⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7166 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u96 Z1439 96),(R u117 Z2743 117),(R Z5396 u26 26)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z7488 u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u4 Z1838 4),(R u121 (R u117 Z3136 117) 121),(R (R Z5835 u60 60) u62 62)⟩,⟨⟨Z811,(R (R (R Z7841 u47 47) u64 64) u128 128),Z811,Z811⟩,Z2224,Z3671,Z6274⟩,⟨Z1125,(R (R Z2479 u47 47) u64 64),(R Z4416 u62 62),(R (R Z6730 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6909,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2598,(R (R Z4688 u50 50) u62 62)⟩,⟨⟨(R u4 Z339 4),(R (R Z7271 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u96 Z1637 96),(R u53 Z2817 53),(R Z5490 u91 91)⟩,⟨⟨(R u68 Z592 68),(R (R Z7632 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u38 Z1945 38),Z3351,Z5962⟩,⟨(R Z942 u23 23),(R Z2290 u106 106),Z3760,(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z6981 u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u121 Z1270 121),(R (R Z2690 u50 50) u60 60),(R Z5179 u50 50)⟩,⟨⟨(R u68 Z377 68),(R (R Z7342 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1706,(R Z2906 u128 128),(R Z5570 u62 62)⟩,⟨⟨(R u78 Z693 78),(R (R Z7722 u64 64) u128 128),(R u78 Z693 78),(R u78 Z693 78)⟩,Z2073,Z3428,Z6038⟩,⟨(R u68 Z1006 68),Z2346,Z3830,Z6526⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7079 u47 47),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1349,Z2718,(R Z5336 u26 26)⟩,⟨⟨(R u65 Z431 65),(R Z7441 u47 47),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1815,(R u121 Z3028 121),(R Z5790 u50 50)⟩,⟨⟨(R u15 Z719 15),(R (R Z7793 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,(R u42 Z2151 42),Z3582,Z6170⟩,⟨Z1076,(R (R Z2449 u79 79) u103 103),(R Z4288 u26 26),(R Z6662 u47 47)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7180,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1485,(R u117 Z2748 117),(R (R (R Z5406 u26 26) u50 50) u62 62)⟩,⟨⟨(R u4 Z555 4),(R (R Z7528 u47 47) u94 94),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1854 68),(R (R Z3205 u122 122) u128 128),(R Z5848 u62 62)⟩,⟨⟨(R u65 Z851 65),(R (R Z7848 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2236,Z3684,Z6298⟩,⟨(R u87 Z1157 87),Z2485,(R (R Z4532 u50 50) u103 103),(R Z6803 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6923,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1208 u32 32),(R Z2608 u122 122),(R (R Z4722 u60 60) u62 62)⟩,⟨⟨(R u4 Z346 4),(R (R Z7286 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u117 Z2834 117),(R (R (R Z5496 u50 50) u60 60) u91 91)⟩,⟨⟨(R u78 Z632 78),(R (R Z7659 u64 64) u128 128),(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z2001 u47 47),Z3357,Z5978⟩,⟨(R u4 Z976 4),(R Z2294 u106 106),Z3786,Z6442⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7008 u64 64) u128 128),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1282 u91 91),Z2695,(R Z5188 u62 62)⟩,⟨⟨Z387,(R (R Z7382 u64 64) u128 128),Z387,Z387⟩,(R (R Z1763 u102 102) u106 106),(R Z2910 u128 128),(R Z5582 u62 62)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z7732 u64 64) u128 128),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,(R (R Z2079 u102 102) u103 103),Z3469,Z6082⟩,⟨(R u68 Z1013 68),(R u38 Z2350 38),Z3868,(R (R (R Z6568 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7106 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1394,(R u53 Z2735 53),(R (R Z5369 u26 26) u103 103)⟩,⟨⟨(R u78 Z478 78),(R (R Z7460 u64 64) u128 128),(R u78 Z478 78),(R u78 Z478 78)⟩,(R u4 Z1825 4),Z3086,(R (R Z5814 u60 60) u62 62)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z7814 u64 64) u128 128),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R (R (R Z2210 u41 41) u47 47) u59 59),Z3591,Z6190⟩,⟨Z1090,(R (R Z2453 u79 79) u103 103),(R (R Z4308 u26 26) u62 62),Z6674⟩⟩,⟨⟨⟨Z228,Z7193,Z228,Z228⟩,(R Z1497 u94 94),(R u53 Z2757 53),(R (R Z5417 u26 26) u62 62)⟩,⟨⟨(R u4 Z563 4),(R (R Z7560 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1862 68),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R Z5857 u50 50) u60 60)⟩,⟨(R (R Z888 u26 26) u50 50),Z2240,Z3719,Z6314⟩,⟨(R u87 Z1162 87),Z2493,(R Z4600 u50 50),(R (R Z6838 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6931 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 (R u87 Z1213 87) 96),(R (R Z2634 u49 49) u59 59),(R Z4732 u62 62)⟩,⟨⟨(R u4 Z353 4),Z7298,(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u117 (R u87 Z2847 87) 117),(R (R Z5504 u62 62) u91 91)⟩,⟨⟨(R u78 Z679 78),(R (R Z7681 u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u38 Z2033 38),Z3412,Z6002⟩,⟨(R u4 Z984 4),(R (R Z2319 u47 47) u61 61),Z3793,Z6462⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7026 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1328,Z2707,(R (R Z5319 u26 26) u91 91)⟩,⟨⟨(R u65 Z415 65),(R (R Z7394 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1773,(R u121 Z2938 121),(R (R Z5726 u50 50) u103 103)⟩,⟨⟨(R u15 Z706 15),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,(R u121 Z2121 121),Z3493,Z6102⟩,⟨(R u53 Z1043 53),(R u78 Z2378 78),Z3882,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7144 u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u96 Z1431 96),(R u117 Z2739 117),(R Z5390 u26 26)⟩,⟨⟨Z517,(R (R Z7478 u64 64) u128 128),Z517,Z517⟩,(R u4 Z1833 4),(R (R Z3100 u122 122) u128 128),(R (R Z5825 u50 50) u60 60)⟩,⟨⟨(R u78 Z799 78),(R (R Z7829 u64 64) u128 128),(R u78 Z799 78),(R u78 Z799 78)⟩,Z2217,Z3620,(R (R Z6230 u64 64) u128 128)⟩,⟨Z1114,Z2469,(R Z4356 u91 91),(R Z6690 u47 47)⟩⟩,⟨⟨⟨(R Z277 u102 102),(R (R Z7201 u64 64) u128 128),(R Z277 u102 102),(R Z277 u102 102)⟩,Z1553,(R u117 Z2783 117),(R (R Z5429 u62 62) u91 91)⟩,⟨⟨(R u68 Z577 68),(R (R Z7587 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u53 (R u38 Z1879 38) 53),(R (R (R Z3237 u47 47) u59 59) u61 61),(R (R Z5862 u50 50) u62 62)⟩,⟨Z913,(R u42 Z2253 42),Z3732,Z6334⟩,⟨(R u87 Z1172 87),(R Z2503 u128 128),Z4660,(R (R Z6862 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16107 ok16107)
