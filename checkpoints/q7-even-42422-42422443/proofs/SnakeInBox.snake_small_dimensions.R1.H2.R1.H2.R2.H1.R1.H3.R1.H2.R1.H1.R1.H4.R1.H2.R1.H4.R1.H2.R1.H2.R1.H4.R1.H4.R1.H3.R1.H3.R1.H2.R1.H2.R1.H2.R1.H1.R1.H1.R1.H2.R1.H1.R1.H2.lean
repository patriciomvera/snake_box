import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30323 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1105925) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 1135009369000886330) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027648652) (lf 15235530844) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16174948529) (lf 7674593222366639472676) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812045835) (lf 13691297868) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 999883789201260558) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 891817192441036860) (lf 2072827) (lf 2072827))) (node (node (lf 12147925139) (lf 1135030260460388448) (lf 12147925139) (lf 12147925139)) (node (lf 833265998702641304) (lf 1022405085873045518) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1013431976446263456) (lf 6789194534027151147028) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359007)) (node (node (lf 103364831641740) (lf 102266661453876) (lf 103364831641740) (lf 103364831641740)) (node (lf 1026930679425286276) (lf 1022408385884373028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 999895884634652698) (lf 811051) (lf 811051)) (lf 3293529))) (node (node (node (lf 1335435) (lf 138547391594542) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 13690847308) (lf 1532075) (lf 1532075)) (node (lf 101553901350691461164236816) (lf 855771899526119436) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 7969930279830390702118) (lf 2007219) (lf 2007219))) (node (node (lf 1679501) (lf 131950321729614) (lf 1679501) (lf 1679501)) (node (lf 93091568025198314593222676) (lf 131956831289446) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765696388745191374922) (lf 999890386271125518) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 210015244730486) (lf 122058945577028) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 1677910037) (lf 918833285130780718) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 1022401787740766228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 5903651740395191353366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244337)) (node (node (lf 1335331) (lf 98964100202548) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 1022431475763118118) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 6494001599448057430048) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 122887) (lf 1080962875541815348) (lf 122887) (lf 122887)) (node (lf 15906349197) (lf 1026932873280389196) (lf 15906349197) (lf 15906349197)) (node (lf 6107586627) (lf 7674692288364302270476) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 7969930285327948841008) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288604689) (lf 15436128358) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968597014) (lf 1135026961187274842) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 68725718605901) (lf 122058542530574) (lf 68725718605901) (lf 68725718605901)) (node (lf 17047617760) (lf 7969930296323065118788) (lf 17047617760) (lf 17047617760))) (node (node (lf 12416393365) (lf 117653516173358) (lf 12416393365) (lf 12416393365)) (node (lf 2072765) (lf 1022413882503069718) (lf 2072765) (lf 2072765)) (node (lf 1908841) (lf 7305658333195195957270) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 15369281699) (lf 9371927873127721943092) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 1022435875017654328) (lf 14564270277) (lf 14564270277)) (node (lf 1941709) (lf 828750298540867616) (lf 1941709) (lf 1941709)) (lf 3408241))) (node (node (node (lf 1187975) (lf 102263641718842) (lf 1187975) (lf 1187975)) (node (lf 3288719401) (lf 123153356161102) (lf 3288719401) (lf 3288719401)) (node (lf 119311441649815) (lf 6493920524759159963662) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 1044939579503476792) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111379) (lf 981902375571374166) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1022399588180606988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800609) (lf 855766402504769556) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 127558247841884) (lf 3195149) (lf 3195149))) (node (node (lf 981886983751221386) (lf 1135026961187029038) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 124804905271322) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388457) (lf 122058542596118) (lf 132506789388457) (lf 132506789388457)) (lf 3342663)) (node (node (lf 819747502366670982) (lf 131953610063926) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 981896882577490058) (lf 124807723843652) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129722499121) (lf 7674728328156437577760) (lf 62129722499121) (lf 62129722499121)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 8926117934) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 125356808634426) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551566) (lf 5903597691702104670220) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 8560118002699601379364) (lf 958515) (lf 958515))) (node (node (lf 10403045515) (lf 1035940073541779532) (lf 10403045515) (lf 10403045515)) (node (lf 12282388643) (lf 139652607492186) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297584074776) (lf 6493974567954688507918) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 122058542907452) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 1135032459483644004) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281258) (lf 1022418280012775438) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1892579) (lf 855785094202720276) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 1812127759) (lf 112162266251316) (lf 1812127759) (lf 1812127759)) (node (lf 56630151028807) (lf 1022424878559035428) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941731) (lf 936853186433122330) (lf 1941731) (lf 1941731)) (lf 3490139))) (node (node (node (lf 1597603) (lf 819754097288069172) (lf 1597603) (lf 1597603)) (node (lf 11879669925) (lf 125358016593996) (lf 11879669925) (lf 11879669925)) (node (lf 123709085556881) (lf 7674593209172499939340) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 7674674293757002055728) (lf 2056419) (lf 2056419))) (node (node (lf 79174434898054) (lf 139647037456462) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 16107110512) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 8560081961807954444302) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783935) (lf 972891881472720976) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214797333) (lf 1026919677798285358) (lf 2214797333) (lf 2214797333)) (node (lf 8389107771) (lf 1022413882368851988) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 693636812161368086) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 1022418282294476848) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 855780696961450016) (lf 8389501029) (lf 8389501029)) (lf 3408231))) (node (node (node (lf 1171591) (lf 1135006071204577332) (lf 1171591) (lf 1171591)) (node (lf 1062952877965000844) (lf 14362001486) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14430134419) (lf 122058542514188) (lf 14430134419) (lf 14430134419)) (node (lf 138554908639412) (lf 999917876343930928) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805715087) (lf 16107044871) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091735) (lf 1035953266674679908) (lf 105015777091735) (lf 105015777091735)) (node (lf 1567320846489067596) (lf 7674737325460087685134) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3260675) (lf 122058944774212) (lf 3260675) (lf 3260675))) (node (node (lf 14564139161) (lf 14630469678) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044470) (lf 1022431474689376278) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500755017) (lf 999895884366217238) (lf 66527500755017) (lf 66527500755017)) (lf 3408193)) (node (node (lf 8412526037914533249156) (lf 9371981916323250487348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 124807321976892) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 7674692299359418548256) (lf 7584210991) (lf 7584210991)) (lf 3506545))) (node (node (node (lf 1187973) (lf 12483354682) (lf 1187973) (lf 1187973)) (node (lf 7583703057) (lf 1135033558256894030) (lf 7583703057) (lf 7583703057)) (node (lf 122609976533143) (lf 6124994650483552600078) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 8560172056890246201400) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 117656804851798) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 1022408384273760268) (lf 3825655849) (lf 3825655849)) (node (lf 1585320401323032608) (lf 6493974571253223391252) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3326221)) (node (node (lf 10403094669) (lf 125352379449390) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 1022413883174158368) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 936831192039817238) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457359)) (node (node (lf 1384489) (lf 8043744286519220420662) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1022435875957178438) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 7674737335355692335136) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 376839) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 138550948364346) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 999877191997177868) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 122056797290532) (lf 811091) (lf 811091))) (node (node (lf 13624369291) (lf 1144026464598868044) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 15033368672) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 7674566188674247294990) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347516) (lf 7969930291925018607676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782161559) (lf 1135039056419192944) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104749883086422042) (lf 936826794463068174) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 64328477483077) (lf 8560117993903508357140) (lf 64328477483077) (lf 64328477483077)) (lf 3227943)) (node (node (lf 157231907782670) (lf 8855355988668131672116) (lf 157231907782670) (lf 157231907782670)) (node (lf 98531217821732469624815622) (lf 124805576359972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 999907979262738458) (lf 1958115) (lf 1958115)) (lf 3342685))) (node (node (node (lf 172037) (lf 98964972617780) (lf 172037) (lf 172037)) (node (lf 12684976269) (lf 138552156323916) (lf 12684976269) (lf 12684976269)) (node (lf 1008921229187940496) (lf 999895883695128588) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 7674692308155511570480) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 14630469639) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 17046683768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410684874907) (lf 7305739393590442262542) (lf 120410684874907) (lf 120410684874907)) (node (lf 9408965512754617893054) (lf 122060287754328) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972959257) (lf 12214255662) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 1022425976996937748) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 855771900197208086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408183)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 1022431476434206768) (lf 5973352521) (lf 5973352521)) (node (lf 16980517101) (lf 999895885037305888) (lf 16980517101) (lf 16980517101)) (lf 3539303))) (node (node (node (lf 204807) (lf 12214919222) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 15435874382) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 7674737324360576057356) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 846777891189915704) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 983047) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1135032458745413732) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612375) (lf 936826793993306126) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 122059078991942) (lf 3547567) (lf 3547567))) (node (node (lf 3959644171) (lf 16107044910) (lf 3959644171) (lf 3959644171)) (node (lf 4094107681) (lf 1044959918186889238) (lf 4094107681) (lf 4094107681)) (node (lf 66527500738633) (lf 7305739397988488773654) (lf 66527500738633) (lf 66527500738633)) (lf 3195205)) (node (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 124807186972732) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 8560136014899087638560) (lf 8523735119) (lf 8523735119)) (lf 3539315))) (node (node (node (lf 1253521) (lf 1080966174076698682) (lf 1253521) (lf 1253521)) (node (lf 131953274978448) (lf 125358687682646) (lf 131953274978448) (lf 131953274978448)) (node (lf 9076798002144061571222) (lf 7305586271203111387150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164280) (lf 7969930289725995352120) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161207443) (lf 1080983766396960858) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 1022425976460066828) (lf 8120639529) (lf 8120639529)) (node (lf 123710025179297) (lf 7231844334202947633172) (lf 123710025179297) (lf 123710025179297)) (lf 3277077)) (node (node (lf 12684894357) (lf 138546787581998) (lf 12684894357) (lf 12684894357)) (node (lf 55530505150531) (lf 1022425977802244128) (lf 55530505150531) (lf 55530505150531)) (node (lf 893027) (lf 1044957169407819798) (lf 893027) (lf 893027)) (lf 3260753)) (node (node (lf 7046766631) (lf 1035927977907241014) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1022435876628267088) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194289) (lf 936836689597956128) (lf 16175194289) (lf 16175194289)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 126452763508782) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 1026922977675739194) (lf 3154468875) (lf 3154468875)) (node (lf 62128917192781) (lf 855768600991186956) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 855785095410679846) (lf 2023669) (lf 2023669))) (node (node (lf 1207006482650996740) (lf 1105998) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538661720085) (lf 131956697071716) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 7674584203072756809742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703804) (lf 972880879779774524) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7896026202252887867526) (lf 139646903238776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911211163) (lf 137998239498254) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 122058542579732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408175)) (node (node (lf 794657) (lf 963869282075787316) (lf 794657) (lf 794657)) (node (lf 1035937878814244998) (lf 1022420480646676518) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 1044957169676255258) (lf 1859755) (lf 1859755)) (lf 3473761))) (node (node (node (lf 1220741) (lf 963869285364187188) (lf 1220741) (lf 1220741)) (node (lf 15906349233) (lf 981896877006602316) (lf 15906349233) (lf 15906349233)) (node (lf 8855446076609772716176) (lf 7969822179145682452492) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131109) (lf 972881984928546864) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957263) (lf 15033171975) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 8855419057754612645974) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 999902480899211278) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980517089) (lf 127558248546408) (lf 16980517089) (lf 16980517089))) (node (node (lf 10805780631) (lf 1144016568389681198) (lf 10805780631) (lf 10805780631)) (node (lf 16980091067) (lf 124809469132820) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266394278) (lf 720658409925640214) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035)) (node (node (lf 11342749859) (lf 8265123228703135580212) (lf 11342749859) (lf 11342749859)) (node (lf 14027399367) (lf 1022420481854636088) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 7231952427191074488352) (lf 15906676941) (lf 15906676941)) (lf 3457387))) (node (node (node (lf 598033) (lf 100064618807350) (lf 598033) (lf 598033)) (node (lf 11142328842871013457934) (lf 17046683726) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104419007622332438) (lf 999913475881435148) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800631) (lf 936853188446388280) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 16912449543) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 1135039055815180400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139653010940118) (lf 1044957168870948878) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227913) (lf 122059750080592) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 981902372551442478) (lf 12550627467) (lf 12550627467)) (node (lf 175925887434784) (lf 1022418280818081818) (lf 175925887434784) (lf 175925887434784)) (node (lf 128108608659657) (lf 999902481436082198) (lf 128108608659657) (lf 128108608659657)) (lf 3162439)) (node (node (lf 88859811120685952352403462) (lf 119858981978166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698520779) (lf 127558584090728) (lf 14698520779) (lf 14698520779)) (node (lf 17114734831) (lf 104464342810656) (lf 17114734831) (lf 17114734831)) (lf 3424633))) (node (node (node (lf 1646745) (lf 1144016568860000314) (lf 1646745) (lf 1646745)) (node (lf 3557187603) (lf 138552827412566) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 6493947546356924235790) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 999917876880801848) (lf 1024123) (lf 1024123))) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 124809469067276) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272273) (lf 999887088138846228) (lf 15101272273) (lf 15101272273)) (lf 3211543)) (node (node (lf 87971266199692) (lf 100067638165556) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907571876035) (lf 137999447457824) (lf 125907571876035) (lf 125907571876035)) (node (lf 909411) (lf 720660608948895770) (lf 909411) (lf 909411)) (lf 3178841)) (node (node (lf 3825606697) (lf 8855355991966666555450) (lf 3825606697) (lf 3825606697)) (node (lf 936861435992506508) (lf 124809066020952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177905) (lf 8560262115688654241824) (lf 16175177905) (lf 16175177905)) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 123154228576263) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 117660227125306) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 127558583386204) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 6789194542823244169252) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9597722763) (lf 13690830855) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 131956025983066) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 8559982882616152113166) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 936853188714823740) (lf 2089211) (lf 2089211))) (node (node (lf 12147957909) (lf 1035953267681312868) (lf 12147957909) (lf 12147957909)) (node (lf 101717040758936) (lf 1022407284896333838) (lf 101717040758936) (lf 101717040758936)) (node (lf 827491) (lf 6936768486617095995412) (lf 827491) (lf 827491)) (lf 3408159)) (node (node (lf 2214813719) (lf 9297996781644673400884) (lf 2214813719) (lf 2214813719)) (node (lf 1026932878448541828) (lf 1022413883442593828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 614443) (lf 855785094605373466) (lf 614443) (lf 614443)) (lf 3359067))) (node (node (node (lf 1597579) (lf 138547525812270) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 117661435084876) (lf 1400971) (lf 1400971)) (node (lf 123709085556937) (lf 7674566187574735667212) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 999913477626265638) (lf 2023651) (lf 2023651))) (node (node (lf 3154255887) (lf 131950455947342) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 15436021862) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388745191374874) (lf 855780695753490446) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 210015244730478) (lf 108864402587718) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 2214797335) (lf 12080021550) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 1022405086275698708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 6493947550754970746902) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260721)) (node (node (lf 2617548835) (lf 1135006070466002996) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 1022435873809694758) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 6789149504627947126816) (lf 7584194661) (lf 7584194661)) (lf 3424613))) (node (node (node (lf 188423) (lf 1080962875676033076) (lf 188423) (lf 188423)) (node (lf 846773498378748044) (lf 8855473095452583051340) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107586579) (lf 7969840193544191967244) (lf 6107586579) (lf 6107586579)) (node (lf 16980549861) (lf 936845485690978352) (lf 16980549861) (lf 16980549861))) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 8486529217773582450784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 68725987057741) (lf 1044939576684904462) (lf 68725987057741) (lf 68725987057741)) (node (lf 16913400032) (lf 999913479639531588) (lf 16913400032) (lf 16913400032))) (node (node (lf 14563877013) (lf 8053702702) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866551) (lf 1022418280549646358) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454243941) (lf 999890386807996438) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)) (node (node (lf 12148088997) (lf 8486511179185817124916) (lf 12148088997) (lf 12148088997)) (node (lf 15638012101) (lf 124806918537272) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 999900283083882528) (lf 7584211047) (lf 7584211047)) (lf 3441009))) (node (node (node (lf 1253511) (lf 12482723845) (lf 1253511) (lf 1253511)) (node (lf 3288719377) (lf 1080989262411497550) (lf 3288719377) (lf 3288719377)) (node (lf 135804250415255) (lf 855765302590472206) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 7674728341350577111096) (lf 17114783959) (lf 17114783959))) (node (node (lf 5570207763) (lf 1008923973335646294) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1022401787203895308) (lf 1515577) (lf 1515577)) (node (lf 53332555735073) (lf 7969669061156398088212) (lf 53332555735073) (lf 53332555735073)) (lf 3244301)) (node (node (lf 10805797013) (lf 123153356161070) (lf 10805797013) (lf 10805797013)) (node (lf 13624713411) (lf 124809469181978) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110461640) (lf 1044939577221775382) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357)) (node (node (lf 1035920284480454790) (lf 12214796342) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 124809469526084) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 882793494069411872) (lf 62129454063665) (lf 62129454063665)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 9060335662) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 126456320278586) (lf 15637749925) (lf 15637749925)) (node (lf 12322920480632667160590) (lf 6051171644292049518604) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974947) (lf 999902482375606308) (lf 974947) (lf 974947))) (node (node (lf 11476787339) (lf 1080976068271767559) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987383320) (lf 6789122473134578204686) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68727329366109) (lf 1044939579771912252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 1135033558995271782) (lf 3691175955) (lf 3691175955)) (node (lf 11585104750433446281242) (lf 1022420479036063758) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1859779) (lf 7231952420594004721684) (lf 1859779) (lf 1859779)) (lf 3260709)) (node (node (lf 157232310468630) (lf 8043699249423435006004) (lf 157232310468630) (lf 157232310468630)) (node (lf 56630687899719) (lf 1022425978070679588) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056429) (lf 972881983452151834) (lf 2056429) (lf 2056429)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 837768495663366196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025451) (lf 126457528238156) (lf 12685025451) (lf 12685025451)) (node (lf 132506252353737) (lf 6789194529629104635916) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 999900284157624368) (lf 2056403) (lf 2056403))) (node (node (lf 79174434898054) (lf 14362402902) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025301) (lf 138554572243056) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610245066955) (lf 6936804512115580141582) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114718431) (lf 114361960726608) (lf 17114718431) (lf 17114718431))) (node (node (lf 3825410069) (lf 1080962874132037678) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 1022418280415428628) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273252903) (lf 999883789738131478) (lf 57731273252903) (lf 57731273252903)) (lf 3424565)) (node (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 1022420481317765168) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 7674638256163890004000) (lf 7315693645) (lf 7315693645)) (lf 3424615))) (node (node (node (lf 1237127) (lf 1144013270325116980) (lf 1237127) (lf 1237127)) (node (lf 1062952877562298508) (lf 14630469710) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698569923) (lf 7969876222341210996748) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 122057602596912) (lf 2023543) (lf 2023543))) (node (node (lf 11879456911) (lf 16107233392) (lf 11879456911) (lf 11879456911)) (node (lf 135802505339063) (lf 9298194966416557129828) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195735) (lf 891790797719519246) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 7969930297422576746566) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161576596) (lf 15033172014) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17047216314) (lf 124804636835862) (lf 17047216314) (lf 17047216314)) (node (lf 66527500754985) (lf 8560081966206000955414) (lf 66527500754985) (lf 66527500754985)) (lf 3473729)) (node (node (lf 1368103) (lf 1135006070466347060) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1022424880169648188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735143) (lf 7969840204539308245024) (lf 8523735143) (lf 8523735143)) (lf 3359091))) (node (node (node (lf 1253509) (lf 963872583899070522) (lf 1253509) (lf 1253509)) (node (lf 11216124826914795094032) (lf 139646433427534) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 6493929531958414721038) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 7674737348549831868472) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 1135024762902249558) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 1022413881831981068) (lf 8120639543) (lf 8120639543)) (node (lf 1585320401054597152) (lf 6789122476433113088020) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178773)) (node (node (lf 12684845205) (lf 1080990361923141678) (lf 12684845205) (lf 12684845205)) (node (lf 14161633475) (lf 1022418281220735008) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110232232) (lf 999913476552523798) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490127)) (node (node (lf 2751782949) (lf 981884782378696758) (lf 2751782949) (lf 2751782949)) (node (lf 59929625501773) (lf 124807858061382) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577312604388730732592) (lf 891800693324169248) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 1105966) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 7674512144379207122956) (lf 44535523155985) (lf 44535523155985)) (node (lf 811059) (lf 1044925280483508260) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 638981) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 720654011879129102) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675216444) (lf 936852082760745020) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145171) (lf 1135039056553410672) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559987) (lf 1022431474152505358) (lf 105016045559987) (lf 105016045559987)) (node (lf 57731139018789) (lf 855787293226008596) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 1318945) (lf 9298077846437966217268) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1044959919126413348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 999913476820959258) (lf 1958091) (lf 1958091)) (lf 3318163))) (node (node (node (lf 303109) (lf 98965106835508) (lf 303109) (lf 303109)) (node (lf 12685025445) (lf 139651667968076) (lf 12685025445) (lf 12685025445)) (node (lf 1080978823225868432) (lf 855785093665849356) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9224480056518695862450) (lf 999902483180912688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140973581) (lf 14630838362) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 139654889193596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967331868874) (lf 999900281875922958) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114833137) (lf 1044953873557291096) (lf 17114833137) (lf 17114833137))) (node (node (lf 5973155865) (lf 100063611633710) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 1022431474555158548) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 7305631311597431685142) (lf 128108608413863) (lf 128108608413863)) (lf 3424567)) (node (node (lf 55528894308389) (lf 139650057355316) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094345) (lf 1022435874480783408) (lf 7047094345) (lf 7047094345)) (node (lf 16175177933) (lf 8560081971703559094304) (lf 16175177933) (lf 16175177933)) (lf 3359083))) (node (node (node (lf 598023) (lf 1008906381149601846) (lf 598023) (lf 598023)) (node (lf 61026184060967) (lf 16107044942) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106587159) (lf 7969885229540465754124) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 999902483717783608) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1106040) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 9298240003512342544486) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269373654) (lf 999913476015652878) (lf 123160269373654) (lf 123160269373654)) (node (lf 3383707) (lf 1044957172629045318) (lf 3383707) (lf 3383707))) (node (node (lf 6107389979) (lf 983086) (lf 6107389979) (lf 6107389979)) (node (lf 4094042145) (lf 1022405086678351898) (lf 4094042145) (lf 4094042145)) (node (lf 66527500738601) (lf 7674674279463350894614) (lf 66527500738601) (lf 66527500738601)) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 12214452278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1044959920737026108) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 891817190561988640) (lf 8523735087) (lf 8523735087)) (lf 3252619))) (node (node (node (lf 1384593) (lf 102263507845178) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 675618015605342222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 936849883737489464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013756563) (lf 119855828107354) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 1022431474018287628) (lf 8120639513) (lf 8120639513)) (node (lf 15101321425) (lf 7674566191972782178324) (lf 15101321425) (lf 15101321425)) (lf 3293461)) (node (node (lf 12684894349) (lf 1144052852273938478) (lf 12684894349) (lf 12684894349)) (node (lf 11953832472922519257092) (lf 1022431475360464928) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1007725) (lf 6493974574551758274586) (lf 1007725) (lf 1007725)) (lf 3342673)) (node (node (lf 3288670245) (lf 9298239977124063477814) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 124808529150032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507191877809) (lf 999913477223612448) (lf 132507191877809) (lf 132507191877809)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 131948911902725) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 9371972912422530613306) (lf 3959775267) (lf 3959775267)) (node (lf 101553310987325458780586000) (lf 6051252709085342334988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 8560118003799113007142) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 117656804573262) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593337380) (lf 15301804132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866572952) (lf 6789149494732342476814) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089087) (lf 999917877149237308) (lf 2089087) (lf 2089087))) (node (node (lf 963870386017198214) (lf 1144052852743716988) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029098) (lf 124809469083662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705812644005) (lf 7674728321559367811092) (lf 134705812644005) (lf 134705812644005)) (lf 3440943)) (node (node (lf 15100813465) (lf 1026919677798498356) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 124807321796646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 6789140497428692369440) (lf 2056395) (lf 2056395)) (lf 3490145))) (node (node (node (lf 1351813) (lf 981883683873701940) (lf 1351813) (lf 1351813)) (node (lf 15906250893) (lf 1008918474770874444) (lf 15906250893) (lf 15906250893)) (node (lf 1728595) (lf 828739303424589836) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 104465416552496) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 8486529212276024311894) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 936853185627815950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17047716080) (lf 7674737355146901635140) (lf 17047716080) (lf 17047716080))) (node (node (lf 12416393367) (lf 13690830894) (lf 12416393367) (lf 12416393367)) (node (lf 1548469) (lf 1044959918052671508) (lf 1548469) (lf 1548469)) (node (lf 8781695141208057757862) (lf 999887088273063958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391803)) (node (node (lf 99517145063587) (lf 8855419039062914973748) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564270279) (lf 124807321944120) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 7305739403486046912544) (lf 1941733) (lf 1941733)) (lf 3539307))) (node (node (node (lf 598041) (lf 1135007170581987382) (lf 598041) (lf 598041)) (node (lf 11142328842871013425166) (lf 1035945568885194830) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 119311441748119) (lf 8560226075896518934540) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 972881985465417784) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252850316) (lf 16912539772) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651925142) (lf 124807724097604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139652943790294) (lf 5903633724897170210836) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260681) (lf 1044949469739319376) (lf 3260681) (lf 3260681))) (node (node (lf 14698111115) (lf 1080981565829988398) (lf 14698111115) (lf 14698111115)) (node (lf 175925887369248) (lf 1022420479841370138) (lf 175925887369248) (lf 175925887369248)) (node (lf 132506789404873) (lf 936853186164686870) (lf 132506789404873) (lf 132506789404873)) (lf 3211591)) (node (node (lf 100616656707747) (lf 123157516910646) (lf 100616656707747) (lf 100616656707747)) (node (lf 13758980235) (lf 1022425980218163268) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 122058542678048) (lf 17114718439) (lf 17114718439)) (lf 3449251))) (node (node (node (lf 1646761) (lf 1144016568994218042) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 139652339056726) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 855768601125404686) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 122058139467832) (lf 1040507) (lf 1040507))) (node (node (lf 1243006692703223812) (lf 1026943869269082208) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 833265998702641304) (lf 1044959917515800588) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622460577) (lf 8560009907512451268628) (lf 123709622460577) (lf 123709622460577)) (lf 3277079)) (node (node (lf 103364831690900) (lf 8043600170231632674868) (lf 103364831690900) (lf 103364831690900)) (node (lf 125907840311491) (lf 124809469231136) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 999887088541499418) (lf 909387) (lf 909387)) (lf 3211609)) (node (node (lf 7046832169) (lf 918836586618650682) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 138003205554264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145169) (lf 122056528855072) (lf 16175145169) (lf 16175145169)) (lf 3473791))))) (node (node (node (node (node (lf 548871) (lf 98964972404782) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 119859250413626) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551622) (lf 138004279394396) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974965) (lf 8560081973902582349860) (lf 974965) (lf 974965))) (node (node (lf 10403029131) (lf 13691314252) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 14630715482) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 6051252710184853962766) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056411) (lf 972881985733853244) (lf 2056411) (lf 2056411))) (node (node (lf 810731505810817156) (lf 1080989263955099748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 1022408384407977998) (lf 101716906541208) (lf 101716906541208)) (node (lf 843875) (lf 7674638249566820237332) (lf 843875) (lf 843875)) (lf 3490079)) (node (node (lf 2214813711) (lf 9371783757939645825076) (lf 2214813711) (lf 2214813711)) (node (lf 1026932878649892996) (lf 1022418281489170468) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 109412288176133264657432618) (lf 999900282681229338) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391835))) (node (node (node (lf 1335443) (lf 139646903238702) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579145) (lf 999887087601975308) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 999917875672842278) (lf 2023635) (lf 2023635))) (node (node (lf 5301739535) (lf 9060679758) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388745191309338) (lf 7674638246268285353998) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1720444884832141422) (lf 122059079794758) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410071) (lf 963869282075574318) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1022407285298987028) (lf 1548349) (lf 1548349)) (node (lf 8707908163813707907236) (lf 855768601662275606) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309873)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 124805710577702) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 6789194540624220913696) (lf 8389533805) (lf 8389533805)) (lf 3457381))) (node (node (node (lf 319495) (lf 98964972961844) (lf 319495) (lf 319495)) (node (lf 1062952877965000868) (lf 1035940072535146572) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698602707) (lf 8560136003903971360780) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 999913478297354288) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436219409) (lf 16107044869) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 8855464099248444571744) (lf 105015777091763) (lf 105015777091763)) (node (lf 1567305453124927564) (lf 7674728318260832927758) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371))) (node (node (lf 12416458905) (lf 138546787237934) (lf 12416458905) (lf 12416458905)) (node (lf 12819316918) (lf 1022420479572934678) (lf 12819316918) (lf 12819316918)) (node (lf 66527500755045) (lf 855780696290361366) (lf 66527500755045) (lf 66527500755045)) (lf 3350935)) (node (node (lf 15369314469) (lf 8486529193584326639668) (lf 15369314469) (lf 15369314469)) (node (lf 14564335817) (lf 138001058070584) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 8560118000500578123808) (lf 8523751535) (lf 8523751535)) (lf 3457393))) (node (node (node (lf 1384583) (lf 12483338298) (lf 1384583) (lf 1384583)) (node (lf 7583703087) (lf 125352379449422) (lf 7583703087) (lf 7583703087)) (node (lf 122609976631447) (lf 999880490666328078) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 882806688208945208) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 1026938371845161046) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1022405085738827788) (lf 3825655861) (lf 3825655861)) (node (lf 53332287299617) (lf 999881590580625428) (lf 53332287299617) (lf 53332287299617)) (lf 3260685)) (node (node (lf 10805797005) (lf 1035953265466703918) (lf 10805797005) (lf 10805797005)) (node (lf 14161584323) (lf 1022407286104293408) (lf 14161584323) (lf 14161584323)) (node (lf 1080992019110461608) (lf 999906879482658838) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055)) (node (node (lf 8486322021408760414342) (lf 138550679928886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 1044959921273897028) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992464) (lf 999906880153747488) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 376837) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 131953878499386) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 6493893502061884063756) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 104464611246116) (lf 974931) (lf 974931))) (node (node (lf 13624270987) (lf 1080976069815566412) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509769) (lf 855771899660337166) (lf 123709622509769) (lf 123709622509769)) (node (lf 68726792364093) (lf 8560172059089269456956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 1144040758115811430) (lf 5838921751) (lf 5838921751)) (node (lf 11585104750433446215706) (lf 1022424877082640398) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1859747) (lf 7969822183543728963604) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 157232310468622) (lf 8265060178308352278580) (lf 157232310468622) (lf 157232310468622)) (node (lf 56630687948871) (lf 1022431475628900388) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 104463940157466) (lf 1941707) (lf 1941707)) (lf 3195229))) (node (node (node (lf 1089541) (lf 918833288956182580) (lf 1089541) (lf 1089541)) (node (lf 11879669901) (lf 131955086458956) (lf 11879669901) (lf 11879669901)) (node (lf 132506252353681) (lf 855780695619272716) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 8560118009296671146032) (lf 1859795) (lf 1859795))) (node (node (lf 9664848006) (lf 14630469637) (lf 9664848006) (lf 9664848006)) (node (lf 6936804533563976614036) (lf 139654083887216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610245066907) (lf 855785093800067086) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114718399) (lf 122059750883408) (lf 17114718399) (lf 17114718399))) (node (node (lf 5972893717) (lf 1135006070465789998) (lf 5972893717) (lf 5972893717)) (node (lf 8389107765) (lf 1022420479438716948) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563847118798918) (lf 6493974572352735019030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 1022424879364341808) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 7969786161343779700768) (lf 8389501005) (lf 8389501005)) (lf 3457383))) (node (node (node (lf 1368199) (lf 1144013270459334708) (lf 1368199) (lf 1368199)) (node (lf 1062952877964951692) (lf 15033172046) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14698569875) (lf 999906878811570188) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 855787295641927736) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940559) (lf 983045) (lf 14026940559) (lf 14026940559)) (node (lf 101717107859607) (lf 9371981942711529554020) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 999907978457432078) (lf 140202833862875) (lf 140202833862875)) (node (lf 3416479) (lf 999913479773749318) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 15301640238) (lf 1269787) (lf 1269787)) (node (lf 17047216310) (lf 124809469149206) (lf 17047216310) (lf 17047216310)) (node (lf 66528037642341) (lf 6936804516513626652694) (lf 66528037642341) (lf 66528037642341)) (lf 3522881)) (node (node (lf 56628540153895) (lf 9372080995515052818484) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1022425979681292348) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 846764697050382368) (lf 7449927759) (lf 7449927759)) (lf 3391859))) (node (node (node (lf 1384581) (lf 1008908580172857402) (lf 1384581) (lf 1384581)) (node (lf 16174686377) (lf 119861129461846) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 6789077437138304417806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 891813887463702584) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403111059) (lf 1144031962157006934) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136281) (lf 1022418279878557708) (lf 66524279136281) (lf 66524279136281)) (node (lf 123710025179345) (lf 6936696429023057936404) (lf 123710025179345) (lf 123710025179345)) (lf 3195157)) (node (node (lf 12684845197) (lf 126451891093550) (lf 12684845197) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 1022420480244023328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992018976014504) (lf 999917874599100438) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211601)) (node (node (lf 3288670247) (lf 8486529194683838267446) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 124809469542470) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194345) (lf 999907979665391648) (lf 16175194345) (lf 16175194345)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 119855827861550) (lf 1335429) (lf 1335429)) (node (lf 3154468899) (lf 8855419042361449857082) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192783) (lf 999880490532110348) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 6789194543922755797030) (lf 679987) (lf 679987))) (node (node (lf 1206973497100812292) (lf 1089614) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538930286613) (lf 139653010145376) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687640) (lf 999887087736193038) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050138345532) (lf 999913479102660668) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 819738705199775878) (lf 138547391594616) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105016045559963) (lf 1022435872199081998) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 999902481301864468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326247)) (node (node (lf 270361) (lf 9371864822732938641460) (lf 270361) (lf 270361)) (node (lf 127008023044291) (lf 1022413883576811558) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 999917874867535898) (lf 1958059) (lf 1958059)) (lf 3408225))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (node (lf 11879620749) (lf 8486466156383682871372) (lf 11879620749) (lf 11879620749)) (node (lf 1080987069898653840) (lf 7231952416195958210572) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007157) (lf 8560136023695180660784) (lf 2007157) (lf 2007157))) (node (node (lf 2214731791) (lf 15033171973) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 8412697199984778100822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967331868826) (lf 8560117990604973473806) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114833121) (lf 14899724380) (lf 17114833121) (lf 17114833121))) (node (node (lf 84628054252200188107210772) (lf 12482723886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548475) (lf 1022435872601735188) (lf 1548475) (lf 1548475)) (node (lf 131407143297191) (lf 7674566193072293806102) (lf 131407143297191) (lf 131407143297191)) (lf 3473719)) (node (node (lf 10773132748219717271556) (lf 963869284357554228) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047159881) (lf 124806381666352) (lf 7047159881) (lf 7047159881)) (node (lf 1974509) (lf 6936804522011184791584) (lf 1974509) (lf 1974509)) (lf 3391851))) (node (node (node (lf 204817) (lf 1026920779524898870) (lf 204817) (lf 204817)) (node (lf 11142049619144025096206) (lf 983118) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 48934106488855) (lf 999907978323214348) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 8560136028093227171896) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 16912449541) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322647) (lf 1135033558257041510) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621479638) (lf 999917874062229518) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178761) (lf 999917878491414608) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 16912449582) (lf 12550627475) (lf 12550627475)) (node (lf 3825606689) (lf 1022407285701640218) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642281) (lf 999900282412793878) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 963870381587415094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521091) (lf 124807724646468) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 936853186835775520) (lf 7449731119) (lf 7449731119)) (lf 3375481))) (node (node (node (lf 1646737) (lf 102263642062906) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 131955757547606) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 999881590177972238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543862660726840) (lf 999913478834225208) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161240211) (lf 1135026961187028999) (lf 14161240211) (lf 14161240211)) (node (lf 94300641405253634983526424) (lf 1022435872064864268) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025113761) (lf 7969714097152671875092) (lf 123710025113761) (lf 123710025113761)) (lf 3326229)) (node (node (lf 12684796045) (lf 7527091336166825705524) (lf 12684796045) (lf 12684796045)) (node (lf 97926681079912863791333380) (lf 1022435873407041568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 855771900465643546) (lf 893003) (lf 893003)) (lf 3424599)) (node (node (lf 3825541157) (lf 1135007169977974838) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 124809469624400) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177961) (lf 8560226086891635212320) (lf 16175177961) (lf 16175177961)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 131950321729582) (lf 1597575) (lf 1597575)) (node (lf 3959775243) (lf 1135009369001230394) (lf 3959775243) (lf 3959775243)) (node (lf 101553901283135817486237712) (lf 6493974566855176880140) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 104464745463846) (lf 2007267) (lf 2007267))) (node (node (lf 13758472331) (lf 125353386082382) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 138553766936676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 7305658328797149446158) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141422) (lf 122058407903292) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 963870385950048390) (lf 1144052852877934716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029082) (lf 1044959917650018318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 999907978860085268) (lf 128108474179749) (lf 128108474179749)) (lf 3457327)) (node (node (lf 15100813457) (lf 1035926877187457076) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575462789254) (lf 1022424878693253158) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1663147) (lf 6936714450018637217824) (lf 1663147) (lf 1663147)) (lf 3514795))) (node (node (node (lf 1613957) (lf 1026919680013271092) (lf 1613957) (lf 1613957)) (node (lf 12684927117) (lf 8486529206778466173004) (lf 12684927117) (lf 12684927117)) (node (lf 6107619411) (lf 999900281741705228) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 1044939578966605872) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473613) (lf 15301910628) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968695334) (lf 1008926171352268890) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332555817037) (lf 972881982646845454) (lf 53332555817037) (lf 53332555817037)) (node (lf 17047716064) (lf 999907982081310788) (lf 17047716064) (lf 17047716064))) (node (node (lf 14563877015) (lf 1080976068271767598) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 1022405086409916438) (lf 16980091061) (lf 16980091061)) (node (lf 9076843046387410583718) (lf 8560009908611962896406) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440955)) (node (node (lf 125905424130211) (lf 981883682867068980) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012103) (lf 1022424879901212728) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 7674674284960909033504) (lf 16980484301) (lf 16980484301)) (lf 3285391))) (node (node (node (lf 598057) (lf 1135007170716205110) (lf 598057) (lf 598057)) (node (lf 11142328842320922066958) (lf 1135024762163740750) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122610110881991) (lf 8560262104693537964044) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 104465953423416) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1022395190134030348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 6493929535256949604372) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1044957173300133968) (lf 3293449) (lf 3293449))) (node (node (lf 14698373275) (lf 1080983764853276718) (lf 14698373275) (lf 14698373275)) (node (lf 175925618933792) (lf 1022424877887946778) (lf 175925618933792) (lf 175925618933792)) (node (lf 132506789404841) (lf 972881983183716374) (lf 132506789404841) (lf 132506789404841)) (lf 3260743)) (node (node (lf 127005875314855) (lf 125356540198966) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504387) (lf 1022431477776384068) (lf 14698504387) (lf 14698504387)) (node (lf 139654084813030) (lf 1044939577892864032) (lf 139654084813030) (lf 139654084813030)) (lf 3473785))) (node (node (node (lf 7379454317793767374980) (lf 112159246368844) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959840803) (lf 123159932829786) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882121) (lf 7305604285601620901902) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007707) (lf 1044936275599786040) (lf 1007707) (lf 1007707))) (node (node (lf 10182836929063844724740) (lf 1035951068658057312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717040857256) (lf 1022398488803180558) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101272225) (lf 6789140490831622602772) (lf 15101272225) (lf 15101272225)) (lf 3326231)) (node (node (lf 103364831690892) (lf 8264961099116549947444) (lf 103364831690892) (lf 103364831690892)) (node (lf 918844288368394372) (lf 138003608764448) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909355) (lf 8560009910810986151962) (lf 909355) (lf 909355)) (lf 3227993)) (node (node (lf 7046897705) (lf 12482887738) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027697804) (lf 124809469689944) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175145137) (lf 1044923081460252704) (lf 16175145137) (lf 16175145137)) (lf 3506559))))) (node (node (node (node (node (lf 155659) (lf 102263507337262) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 123157785346106) (lf 11879653541) (lf 11879653541)) (node (lf 100949364581849158054887438) (lf 127558584352872) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958547) (lf 828752497564123172) (lf 958547) (lf 958547))) (node (node (lf 13624254603) (lf 981896878013235276) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 138553095848026) (lf 12550856883) (lf 12550856883)) (node (lf 12691900403601495359512) (lf 6125039686479826386958) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 104466221858876) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 125353386246244) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1022413881966198798) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 6936804515414115024916) (lf 1876195) (lf 1876195)) (lf 3522847)) (node (node (lf 2214780943) (lf 918833285265195060) (lf 2214780943) (lf 2214780943)) (node (lf 1630279) (lf 1022420480512458788) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 855787293628661786) (lf 1958125) (lf 1958125)) (lf 3440987))) (node (node (node (lf 1597587) (lf 139647037456430) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 123158993305676) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353741) (lf 7674584201973245181964) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 855785096081768496) (lf 2023603) (lf 2023603))) (node (node (lf 5301985295) (lf 138547525812302) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584816600607743361050) (lf 999895883829346318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783967) (lf 1044943977952641094) (lf 17114783967) (lf 17114783967))) (node (node (lf 5972893719) (lf 1008905279020367918) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 1022408384810631188) (lf 4094124085) (lf 4094124085)) (node (lf 9003074083391570215076) (lf 7305604289999667413014) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413)) (node (node (lf 11208532131) (lf 123157382692916) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1044959919260631078) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 6936768493214165762080) (lf 7584194637) (lf 7584194637)) (lf 3359079))) (node (node (node (lf 581639) (lf 1135006071070359604) (lf 581639) (lf 581639)) (node (lf 1062946280492531852) (lf 1144026463994839116) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134467) (lf 104463000633356) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 972874282710007856) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 16107217008) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 8855473106447699329120) (lf 105015777091751) (lf 105015777091751)) (node (lf 1567320846489067610) (lf 999906878945787918) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139))) (node (node (lf 14563942553) (lf 14362001454) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044470) (lf 1022424877619511318) (lf 139650796044470) (lf 139650796044470)) (node (lf 66528037642343) (lf 7969786155846221561878) (lf 66528037642343) (lf 66528037642343)) (lf 3375425)) (node (node (lf 15369412773) (lf 8855464075059188760628) (lf 15369412773) (lf 15369412773)) (node (lf 15638077641) (lf 1044959920468590648) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 855787294031314976) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 1646727) (lf 12482723847) (lf 1646727) (lf 1646727)) (node (lf 7583703081) (lf 1080990361923141710) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 5903633721598635327502) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 999906881764360248) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1080981567373705302) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 1022407284762116108) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401323098144) (lf 6051252713483388846100) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293453)) (node (node (lf 12684894363) (lf 1080989262411497518) (lf 12684894363) (lf 12684894363)) (node (lf 13624729795) (lf 1022408385615937568) (lf 13624729795) (lf 13624729795)) (node (lf 8855486620552901755048) (lf 999907978994302998) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408207)) (node (node (lf 1035927981061849222) (lf 139650191573046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 1022431477910601798) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992432) (lf 8560172043696106668064) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1089582) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 12483231802) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 7674485122781442850828) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7674728330355460833316) (lf 974899) (lf 974899))) (node (node (lf 11476885643) (lf 1135019265344110668) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 131956428636256) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 7305631307199385174030) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675347548) (lf 999907981544439868) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 1022425976594284558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876069) (lf 999900282278576148) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 157232310435854) (lf 8412634130898297126964) (lf 157232310435854) (lf 157232310435854)) (node (lf 98530627489893313900199942) (lf 1022435873675477028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 122058542628890) (lf 1941675) (lf 1941675)) (lf 3244381))) (node (node (node (lf 106501) (lf 918833289090400308) (lf 106501) (lf 106501)) (node (lf 11476967565) (lf 13691191372) (lf 11476967565) (lf 11476967565)) (node (lf 1080987069898653896) (lf 7674638245168773726220) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1859763) (lf 855787295105056816) (lf 1859763) (lf 1859763))) (node (node (lf 9597698182) (lf 14630821978) (lf 9597698182) (lf 9597698182)) (node (lf 9002857885867424759972) (lf 16912449656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245001371) (lf 7231952417295469838350) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114587327) (lf 118760007237720) (lf 17114587327) (lf 17114587327))) (node (node (lf 3825475609) (lf 1144013269854748718) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 1022424877485293588) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798886) (lf 6789122477532624715798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359031)) (node (node (lf 8338730055520019054755) (lf 12080578612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 1022425978875985968) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 792721501521838112) (lf 16175177957) (lf 16175177957)) (lf 3506535))) (node (node (node (lf 1630343) (lf 100064618463286) (lf 1630343) (lf 1630343)) (node (lf 26941189349415) (lf 15301640270) (lf 26941189349415) (lf 26941189349415)) (node (lf 981902380672499858) (lf 8560172032700990390284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 7674692312553558081592) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1089656) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 9298240002412830916708) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862871) (lf 8560181040999756775438) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 999917877820325958) (lf 3514795) (lf 3514795))) (node (node (lf 3959644179) (lf 15435874350) (lf 3959644179) (lf 3959644179)) (node (lf 4094107697) (lf 138003608682518) (lf 4094107697) (lf 4094107697)) (node (lf 62129454227497) (lf 855785094336938006) (lf 62129454227497) (lf 62129454227497)) (lf 3547567)) (node (node (lf 56628540203047) (lf 102266795671606) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 1022435875286089788) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 999902482107170848) (lf 7449927727) (lf 7449927727)) (lf 3424627))) (node (node (node (lf 1646725) (lf 1026922978548154426) (lf 1646725) (lf 1646725)) (node (lf 16174686353) (lf 123159664394326) (lf 16174686353) (lf 16174686353)) (node (lf 8191327264458147414166) (lf 855766402102116366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164312) (lf 999907981276004408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 1026940570868416602) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 1022424876948422668) (lf 8120639541) (lf 8120639541)) (node (lf 15101321433) (lf 855771900062990356) (lf 15101321433) (lf 15101321433)) (lf 3227925)) (node (node (lf 10805747853) (lf 1135039055815114798) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1022424878290599968) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 122055857766422) (lf 909421) (lf 909421)) (lf 3244369)) (node (node (lf 3825541159) (lf 8855464076158700388406) (lf 3825541159) (lf 3825541159)) (node (lf 59929625468997) (lf 1044959921408114758) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194321) (lf 8560181050895361425440) (lf 16175194321) (lf 16175194321)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 125353251864622) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 981886981401952314) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434513) (lf 999881590043754508) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 8560081975002093977638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797105876965343236) (lf 638983) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 126459138850916) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 6789140487533087719438) (lf 119311374549144) (lf 119311374549144)) (node (lf 114852565098911132447113276) (lf 8560226102284798001212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963853893275631750) (lf 138547525812344) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 124804099964942) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 104463537504276) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359023)) (node (node (lf 270353) (lf 12080234548) (lf 270353) (lf 270353)) (node (lf 963880284776317062) (lf 1022418281623388198) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 122056126201882) (lf 1859787) (lf 1859787)) (lf 3440993))) (node (node (node (lf 1155205) (lf 12080701492) (lf 1155205) (lf 1155205)) (node (lf 12685025421) (lf 8855419052257054507084) (lf 12685025421) (lf 12685025421)) (node (lf 1080987069898621072) (lf 7674674273965792755724) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389599349) (lf 936853187909517360) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288473615) (lf 15033475168) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 8486484176279750525014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126021967331803290) (lf 855787292823355406) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114734817) (lf 127556100358236) (lf 17114734817) (lf 17114734817))) (node (node (lf 10268893333) (lf 102262634922030) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 124804502618132) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266394310) (lf 7969714098252183502870) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)) (node (node (lf 10773348921001831055364) (lf 9298122882434240004148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 1044959919931719728) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 855785095008026656) (lf 16980484325) (lf 16980484325)) (lf 3441003))) (node (node (node (lf 335889) (lf 1026920779659116598) (lf 335889) (lf 335889)) (node (lf 11142328842871013457958) (lf 16912449614) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12618104419557713788950) (lf 7969930265536739541004) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 891817192172601400) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 16912523388) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 9372081023002843512934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139653010940122) (lf 122055320895502) (lf 139653010940122) (lf 139653010940122)) (node (lf 3211529) (lf 8560262142076933308496) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 17046683694) (lf 14698111123) (lf 14698111123)) (node (lf 175925887434800) (lf 1022413882771505178) (lf 175925887434800) (lf 175925887434800)) (node (lf 132506789404901) (lf 855787293360226326) (lf 132506789404901) (lf 132506789404901)) (lf 3342661)) (node (node (lf 88859811120685952419553286) (lf 100063611830326) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 124809066823768) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 972881983854805024) (lf 16175194343) (lf 16175194343)) (lf 3408249))) (node (node (node (lf 1384601) (lf 1135009369605242938) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 14362280022) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 8559964868217642598414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496542763149099064) (lf 972878680756518968) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7748434236364146507923) (lf 1135026961925505114) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 124803965747212) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321377) (lf 720657310414012436) (lf 15101321377) (lf 15101321377)) (lf 3162391)) (node (node (lf 846764701211852940) (lf 819754093462863924) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11953940559313576148996) (lf 124805307924512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 892971) (lf 7305631313796454940698) (lf 892971) (lf 892971)) (lf 3490135)) (node (node (lf 7046766629) (lf 112162668904506) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027697860) (lf 1044959922079203408) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177937) (lf 999917875270189088) (lf 16175177937) (lf 16175177937)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 131948911902727) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 9372080998813587701818) (lf 1400995) (lf 1400995)) (node (lf 101553901350691461298454544) (lf 6789122472035066576908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 999907980068044838) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 126452897726542) (lf 1187981) (lf 1187981)) (node (lf 93091568007182266614972436) (lf 139653278580836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133398278171) (lf 7674593210272011567118) (lf 51133398278171) (lf 51133398278171)) (node (lf 1720444884832141422) (lf 1044938474623041596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1253401) (lf 819754091852234798) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1022399588717477908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705543946405) (lf 999913476418306068) (lf 134705543946405) (lf 134705543946405)) (lf 3522863)) (node (node (lf 123156108083344) (lf 1080962874132250676) (lf 123156108083344) (lf 123156108083344)) (node (lf 1035945575395639430) (lf 1022425978204897318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023323630321834) (lf 738678305993293856) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375461))) (node (node (node (lf 1105927) (lf 1035926879402246196) (lf 1105927) (lf 1105927)) (node (lf 15906152589) (lf 8855464088253328293964) (lf 15906152589) (lf 15906152589)) (node (lf 5839151123) (lf 8560117989505461846028) (lf 5839151123) (lf 5839151123)) (node (lf 8389566517) (lf 999907980739133488) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957261) (lf 15301927012) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695318) (lf 1035947769116541018) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057755) (lf 104463134851086) (lf 68725987057755) (lf 68725987057755)) (node (lf 139654890127584) (lf 8560181070686570725444) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 10805780629) (lf 639022) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 1022407285433204758) (lf 16980091061) (lf 16980091061)) (node (lf 9076870067985174806694) (lf 6789149499130388987926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723)) (node (node (lf 12148056227) (lf 9298140896832749518900) (lf 12148056227) (lf 12148056227)) (node (lf 14027399365) (lf 1022431476971077688) (lf 14027399365) (lf 14027399365)) (node (lf 2072813) (lf 7969822190140798730272) (lf 2072813) (lf 2072813)) (lf 3375473))) (node (node (node (lf 79791760605869320014184452) (lf 1144014369970962486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 119854821228622) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 122055186677772) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 122058542874680) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1022398488668962828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555800657) (lf 6789077440436839301140) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 122060286951512) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 119854821228590) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 1022431474957811738) (lf 4765294659) (lf 4765294659)) (node (lf 132506789388489) (lf 104463671722006) (lf 132506789388489) (lf 132506789388489)) (lf 3293511)) (node (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504331) (lf 1022435875822960708) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 7305793446681575456800) (lf 1974385) (lf 1974385)) (lf 3539321))) (node (node (node (lf 1006739467) (lf 13690830853) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 125358956118106) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 693632414114856974) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007675) (lf 1044957171689521208) (lf 1007675) (lf 1007675))) (node (node (lf 1243022086067363844) (lf 1135030260326170720) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101717040857240) (lf 1022399588314824718) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101206689) (lf 7231862348601457147924) (lf 15101206689) (lf 15101206689)) (lf 3424537)) (node (node (lf 103364428988556) (lf 9297978767246163886132) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412634141899923931268) (lf 1044959918857977888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811083) (lf 855780696558796826) (lf 811083) (lf 811083)) (lf 3277145)) (node (node (lf 11342766245) (lf 102262635085882) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 1044959922616074328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789224625) (lf 1044957170078908448) (lf 132506789224625) (lf 132506789224625)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p30323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc14d4c1b806e00ec60d502985020cc415a502784ea0b9415e50258e3a1cfa811c3b1201d3c8e79186168e2f1fd438b501b83d62e9a807d00f00bd321602f900f0131306e110901a9817306c01b803b181602ec6424c1b806e00ec60d48ff833223fa60dc0b50166306a810c5d70a71407e01d803d1b3637142898db8a03b3c7c3a3501b866a092a3d2c7c70f4940662e5852c8db31f4c36c805e9feb107c7fa805e9ff7017c7fd81b4a02f18f42d4850305660ac40d883250a2e1a4480ac7a30fb61faa37bc7e10ded1f363f487cd0c2d1b6e36d805ea0271dec376c7e30dd9404602f8095201f1b8436b500d897e1304513500b950e2a4c25e8a30a01310b403e5007857e1fe4399c7db0e651f3e3ed87cf0c2d1ca63f487288efb1f4c3be50058eda1b863f186e0a0070d2c16c500181ae01f27ffc09f04913ff625f8a7e9ff71c2436b46db8db603ec3de86f09ff3122c7abc05f1eae1dfa7facff50db13fde3be8ff58fa61dba7f9c26f00f93fc6083818a9fdf3bbc1ab4fed829201f27f5c1250266115a7f4c30d0e8612a27f3c44506d20e5a7f2c2e105b203b409d81169fc707cc0da4fe19f8a12e42cf844d0896088c7efc21f00553f7606b819f00f210da77dc3351df53f6e0b38dd89fb30a3c1468f8e8e871d0c3a7878a9faf19fc7d24fd5843606d27e9c0d5033d1dd63ed87749f971e743b547f38e9e1d0a39ac7350f5b1f1c3d647399f961f9234fc7f30e7219ec34f860f06113f4678f87e49edb19fc7b64f278cfe054c778830b0b063c9a7e7c43d09413f3633f815309493f2e3fa87391de13f263f487949f8f1f943b2c7f50ec914c628285309f8b165c31684b89f870e342964fc1819602aa7dfc5430bcd3ef610683049f770f0c03e4ee98d0e3b9c1908ee9051a0a3c7c84fb99eae017a773c6870b3a08941138ee68f6b1ed43f487669f6f10f422b4fb58a6615a23dcc7b90b093ece33c86570d413ec6343815d096e12d42ce863106451b3636687e69f5f10442f44f858b6a109c1fe4f778cfa0f442d68f768f371a2435d46d38cfa1e6c3698f849f473e8c3ba4fad86a239ea3c1c5c10f053eae11083350f07028412446d38f061a7436986050fca1a3a7d4c7f50f053e1633e84a5094615ec7c246a38cf61a8a7d3c5d10d453e9632c86a08f3719e43f987f70da61b343f287851f491b3e367879a9f4b129425185750c0e1a3a24ac0ed023912462488079092911d67b0871688df11d4312846e9f471f6c3fc4fa18e3e3e7e33d86550b961a7a7cec20503fe148a7cdc5090a1a078a3d9c6d30f6616127ccc5850fca1fd43d947898d9e1e227cbc5ad09823c4633d8f950d1e1f9436987830fe63c427cac3d30ba219ec30286070d3a10d42504f938fd21e127c8c3df07ba00aa7c7c3db07ae00aa21ac4350f093e363198f8b81220dac07a802a9f130cdc2df82449f0f1eac3fc4f858c1a1a727c1c50b0a1a00aa7c0c6570d391d8e3f687c70ec53dfe2f38f7d8fce1fa43e04f7b9dda1efa7bcc5c11e7d3dde3fb86cd0f0a1fcc36987e509821a3c30384a09eeb141c32185b70a453dce28385bb1e7d1c7e7b087f28da31b4438f47ab8fb61eaa17fc2ff0b0914c61c685309ee303441384f6f8142092a7b6c27b06113dae2c184089ed304f408a469d8cf61a727b3c14906093d9610b826504ad3d8e3c18f618fea1f927aec67b0d4a3d7412d471d8f8e1c727afc67b042e09743528f5d8e3a1f1c3fd4f5b815e02b400f8071022d3d66072810483c301340f04f578f7a1b6a7aac36107310ade01d81ff034e0722156c2ad0c420ada075c445096903a607580e90c653d4e140831a9ea3045433581169e9f09fc16d4f4d877210ca7a5c6270c6211b27a4cf491b4a07f46d94f4983f207ec6e24f478072050403e45358a1214d42cf4f45809e3d127a1c20103fe09126f0cf431bce0eac6fa4ddf9bbe0e941d18de09bbf37a41d58dde9e8b0d9c1cb4f4387660ebc6f04f41876e0ee41fb4f3f8d0e08842cf4f3d809a080c03e4f3b895e167a79cc3d90b3d3cde0b1816705693cd60b7817305693cce1e385fb0ad51c263f187089e5f07fc7974f31828a067a797c04d034e07923acc7e10eb13cb6211807c8e771cec3f487029e5719e439c87410da61b3c3f287890946129430385750d2d3ca6053818c9e4f18542534f258cf6196435247cb8fca1b4c39c87cb0612160430b45718ae215dc30b83091e471f3c3ed873c9e4301c42494f1f8fea1ce278ec67b04f619641888f090d3d10d636687f6885f10bc03a84349dcb3b9425d4f1b881e13a278cc2e506b13c5e14082b48a43141c2904f158cd618ca789c68507b212e2788c67b0ba20f4c34e860d09411d36368874c9e1f054c1884f0d821a062a785c67b1e153c1633d8f050da61f9477f873b0d9a1fdc785c6a10d4618142b786909dff0c2c3048efe9e131fdc783c7e90e753c1633d87390fe60c2c30786a09e0709dc1844f0185de0d6277fc30d0aee1a4277ec67b0f061e1436986cd0fca1fdc347856f0d393bee110831e9df30a1c1a642ff8fd21ed217ec2ff00ee0bf277bc6370b5a1a4277ac47b0ca23bce31d82ef0ce53bc633e815306193bbe3a38eed8fea1fca775c6cf0ff93ba625c863106413b9e25c8ee5889611340154ee386ce0e7a2b2c6650d61158e2b1807b0ac9) (ReplayFast.packedGroup 6 0x35b40c38cd4a19b04e408a50cb838e16ec29350c98aea1a3a863c645067e43162df8698a1870ccc34c50c182ba3ba285fc3d9214542f60ae8f12a17716fc85b50b98f1a1cf285bc3410d3142d6110831aa1670a0431950b18b82028420050af8b5218f434750ad811602ba855c2211ea542a60df8244a14f0f6425950a586ca0df2851c5c101420ff277ecefd094215d42bd868f0e3e1a72850c7890ffa1a8284fc199213b11ec2734fa39f46115a84dc56f0d39424e1c385369f3b14dc29e85871f3a424c0f050998e3e1a4284bc7e5212b3bb43515093834e148a848c361072d423e3488fd1061542362ed86610776422e1e48536a1130e1c0838472a10f045400f80aea10b08140f04f5181da3d42841cf93094142061b9907f8eae017a83ec7710fa941ee17182aea0c316dc83050798d9a1f5a83bc0ed0276045283ac149093541ce31c85450ce141c61108320a0df0cc4190477787a610f43d487af1f263f2c3bb84a90816062422c506da0ca1292835c277061541a604480aea0cf071c15750659ec61a5a831c10f0dee1b22830c6430a41417e0448fc0a0bb0224055505b897a3f8282cc4c3203316b434750179ec61a4a7fac5ad09823f8c7b1868e9fd303340564fe5830a13a27f1c43d09823f861e884a09fab06642734fcf841e159a7e1c3d309413e9607681149edf0f442524f5f89963d7622284b29eb711ec3374f0f842e0c42781c0cb01591b1636286c89dff011c7fa4c85805e3212772c679202d1fd63428fe08fd319fc7f447e384120c02054c04901511f8681f8fe48fb7174c7ae45738d0a3b922b8c5730ae11f6633c8efe8fa7196c7e147d18ba63d7a3e3c67f1e1d1dae282876a8f8b19fc78147bd8a0a40623ddc0331fa91ee633e8fce8f6f00cc7f147a780963d6a3d1c5c11edd1e8633d8fa4861b19fc18645158a061452296c5050a5906de01981b6836b00cc0da4375806a0dd21b9c03506e50dde01a8376812b00bc04a4097805e025a04cc02f0131043e021810e81fb00c407e41d3808a074a0eac04503a9074602281d083b301140ec40ff806203fa0ebc04503ad03ee01880fa8723011c1c8438f808e0e3a350c67b0d4114be282852e8f3b1fa43d047718fea1e9a397c7f50e5d1c063fa8700801f1ef400747558f7a1d52385c7bd0e151b963de86e48e471ef4391475d8f7a1dc23a9c7bd0eb91d3e3e987528e231f4c38846ef8fa61bba383c74f0e0d1dde3ce87768e0b1e7438247938f8e1ee23c8c7c70f8904d63ed81348f1b1f6c3ec472b8fb61caa3b9c7db0f451d163a287908eaf1d143ab47618e8a1dca3a8c7450ec11c963c987248e271e4c389470d8f261c32363c7e30d8d1bfe3f1878c8dbf1f8c3a846c58fc21b1230bc7d10c2d16163dd85848dbb1edc2c241358dfe04d202fc6df00bd1b5e36e805e8dab1b5c02f46c98daa017a007c6c9001d1b2e365800e8d8f1b1c0075057836214623c2c1530616185433d830d0b06183c2be869d0fee1fa43c284a89f4f19ec7d343098cfe0c22188c67f06210c2e33f830a861f19fc187468f8cf21a3a34bc6790d2d1a5633c86949def19e477b44a58cfa1292254c67d0951128633e84a0894719f425144a78cfa129a28bc5030a2d14662818518a093013c82450478092411a7b4c04b1ed13f060248fc0a04314248104fab8b823eaa81cc5b320713f9e0278fe69df71a1c77d4f5180963d4282ac1ff03c13e762838f9c9eb300e47ac4f55809e3d527c4c2211f1112560258494a0a717447c040eb8d0a03aa7a9c6871ea53cce1088f3283c701340f141e5809a07920f3c04d03cd0e6e027839a873f013c1cf4399809e0e621cbc04f072d0e76027839c9dc7013c77146b18d061ac22b2c6830ac912de34284b6896b1a1425a43238d0e0c8a25dc685097512ce34284b289731a1425c41af8a1a06ba1b6c50b06d902be02480ae8a7f142429f41178096045a08cc04b02310476025811c8237012c08d40ad809202b2055c0490155041601c8104822b012c08a45238a0e148a29ec5090a7914ee284853a8a73142429c45378a1214da0e4c03b03910dfe01e837e86fb00f41be4383807a0e0a1c0c03d07010e1601e838486371a1c18d431d8d0e0c7218fc687063d0c8634383208a4b141c29245278a0e149a34cc6810d31412e024904aa08700ec8214fc58d0a3f127cdc04d1f351ed63da85848d8b1b140074ff5818a0e947fa40a98152022c046859ea0a30e6c28583690c65089e2cc8227044a18cc827c447089200aa826c027003e0f82775c36b07c2007c227476b8b9614ba352c67b0ba210243528eeb0ed5412e0669046a0930d9c1cc5047811a02aa770c04f08dd38461e7840f0811378e7708e110a263b226cfcde30a26367a822c221066a0594124504380ca006c0e4504199823ab42018ea49ba7374c64684031ba940fe025804d05c135e66bc8d390312324a81ec5050b9e197481f4fc9842e40f23f3cfc90fcd40fe0e7852ea07b174c34fc6790d3d40ee31e85a90d2319e43485039806e00f42138400a06f1ccc3f5503589e2067a819c03900762cb45c38297177140c6110824a9ddf3bbc1ac4e19839e38627b0c2171ed91a4e33c86929e07085c781422b8456167a34fc6911ec21a7a3b4c7c70ed140be0cc8358a05b1fc43a683569f4319e47d08690a057)) (q (ReplayFast.packedGroup 6 0x13845f852818a0e143410581c8a4ff10f4251527d8a0e142c1c0527b8a12142c22e839aa4f30944392527785762cf293ac4df16e549ce5c98b3b052e2f1a938c3bf070149be5e38355176d49b65c28513177949ae5bb8bc306aa2ed2934c14900fa0834104824697fb08240e44bed8c82144c14d4b4d97da2ff422a8b4ca4cf08040f14eff88063bfa932c0d9086d498e1a092618c861a6292fc15b02ae00aa92ec5c524b7193434e50ff8c8e43fa7dac3bd1f693d5e7ab84848ea71d4c3bf52598b76148292bc0d708613ed61028fb480a70d841c04051800a0144029848506ee49563aa877ea4a704f423092518776125a235d1ef0229119e233846b0c65493e10181e49eb304dc7ac524d8402083c29e524b83920adc1058538851b0a34112831aa10b14fc8428536a49316e41bd8526a48f170412552038c72480a068c0d101b20fea922c0c920b9490e1ec84b6a483053491fc43d095143d63d082eb21ea1fe291ec3430ac948ee2d4854520f53bf632b843d1df941967f184c120c9426684c869c9dfb12fc77e47d38a0a1f4a91cc139022d48de31884ad1dce0c8a253cf63094d48d63478f631f853f9620a83d30b8e169425f868f0fda1f943f787691f521b3c2048fe5094948ce26886b0a46304ec08d522f8ee21f92916c7ed0f221792915c44508d948a636686909dd312b477452278b760922912c3cf0809488e2a6866ea4431fe43c6866ea43f132c075521d8996429a90dc69d0afa0c2290cc671242f1e343e1502b85de40aa90ac2870635484e8b5869ca4230f0c1c2520f9ec6128a80ed01d06ad48363418665241709fc31952098cd218ca7bdc5c50c9a15347bd869ca0f71fec3fc87a50f1a145c33881b120f5481e31382aea3ef47dc3fd479d8f3a1f028c7d18f0ff148162a68517240219c2901c54d0a2948063ce87d6a2571e9489551ff828e47f606b819ea3f70a1408082b0a3f3150c28a51f78f22179a8fac63f06561a4282bc36f20ad43fe2dd90fe9ef73dec2f251f3852e06d28f8c11923df03c407786328803161c2c983fa87f310042c683f8a3db0a0c14482faa3d70a341128320a39b0e8c1af80fb239a0dca8f4c5bb0a45479e3a88714a3cb163c2ce83fca3c7191c29346fd8ea21bf28f0c0f9052e0acc4d451df808e010c6b351dd8bb61ac2392c6d70e4a09aa8edc3730eae1ba28ecc07b22d9475e06c8438a29f01dc8a751d583fa32128e9c147033d47462c3859307f9473e0928c84a39b1d5c37a51cb9e3e47263a38358a38f01ec03984369eff16947bf51c587521b628e1c0d9086e470603d8270a37f169431f91bd865a1a428ddc58d0b3a091216fc6450d310b5e16f862705ad46e609680df08aa043a8dbc0f30c6546d606680aaa367037c07d51b18dde1c82379c1ab03911b9e28d81c880bb14742b6405b80b6016402e81b50e1a1bcc37391af81fa001c04a51ada2a603ea8d5c51d070146a607080faa34f1bb407d51a58e1a1bca8d1c5bb0b3e08bc291440787460eac20351a18106031c055519f8c5e188c16e460b8c16184c8cec69d23373c241845199840e07227bfcf7f0d1d465e13a82e50535465606a8f309f7700f47dd5193951a12fc5405191888a11c28c7c78d0ce1463621e8a86a317183c1845189816e02d46d5518782820a9c1825185818602e46444cff806200d40198cfe83af07b40eb51839692061c589518182820ad25d1cbe9174614ac5ff517f8592046a8bec07300e20c128bdc2c902760c0a8bccdaf1c8e13947215177956218ec4d95175a09e11c23dec6551f3e3e1c3de51738c4e18c42385171842e09628b7c083015545b603c8302a2d71e343fc5169834606d28b3c03d006e0fea39dc2171e521cec18651658d9a0cb434951638d0e0a1c78a516184420c7a8afc6210641457609c811aa2b7032405651598ba61a72646c1891919455e31b8692a2ab0a1c1a1831ca2a71b94378515184ee0c9c185514f80e209c28a6c369089d45267dc9148a2971934350513f821a197c89f51498efe121a870c15321c1451e05f8421228b401404b51438b5a1a528a0c0ed022d44fe172913d84ea0afa89dc221066a0c6a89cc69b09ad44de3fe87ef0d461a842b786050d1d44d60a991309e1b066478650e186524382899c595064544c619487d8a25f085c778512d8c9a443a893c78b0f121fcc3fe9126a25706c428b5129879215b2893c6a30d4215f43078310a24b0cac3e251238ba61a8a890c28903c5447e10b87c6a23b15dc34b511b8176026288cc1c70569445e1988f52a1130cc487e4f19865a3c620c7c18f2112444a88ac20704e1444e1e985d50815444617586728b0b1b442c250678c8e419a887c68f221b1c7c350510b844e0c82884c6670c65441e041802aa20b0e941c851038ba23c92832c5ad20c9440609b8114a1ff071c29147358cba073c81e8735057943f6140831ca1f717543d950f98a8214e287bc63f0d2543d63c68672a1e7029c2ea8258a1e3097c7d550ef80f601dc24d50ed814e175470850eb8c6e41627dbc10d1f6d43a62ce8248a1cf10f453a50e587a6029c2ea8408a1c709ec18550e19e560c2a86fc13d02353e3635686a91f1a3cfa86ec147093601d40cf50db8b0612a286ccf630949435e0a28302a1ab115476850d380e210e2868c281056141c619a9070a19f) (ReplayFast.packedGroup 6 0x289c5498fab04be1acc4a58a9526f62932878c24d140e0cd411086870b4222ec45b850721e22a542ec859f0d662a4c2d68a270f463f640e0907102aa3e3a878c24d140e0cd48789261152543c62b7824d140e2a44326869d0ffe1d3417785ad065a289c8788356a6f73e9c3fd871d21e509361268341152616b451385a915164e1c4d3863f04ee0c9c2d088bb116e2a44177937b152a1a0c2ec8fdf14fa054c13b85750aee0c3c39e87410e561e343c4829d0952183421e84430ce219cc1da90129fbf028428383d90fea0ffc2cf815702b60dec7ef537fa03a4bca126d387134e0c9c9bf85a111764e1454a86b3152616b451380a10d5e2a441778e4d22fa4a4c9c581411e8e3ef4104824ca7173cc40c0537fa6fe4e264d39387a70e431c5495387867622ec45b85a90b5a2a2c9248a26a6ff4dfc8a88f1f0e8e1cf4395873f0ed209dc19385a1117622dc9c28a9515220bbc31d829d053603e40d886b3152616a42d68a8b144e0d5c1ac80a104be064c12381790b3a087c8f283ff129610341bd8a4d24be439453e538584ee0c9c9bd53838fe61fc434953819e3e0c22924c647038e1e8c9248223043e00ac142810105694dfe0a6937f02a629f29bfd243144e16b42d58a9315164df61a09260a6f74ddc3268a90a6f34c4c29b53778ade15dc8ce53758cd214fa9b9c0a70baa1a743fd871d0ed2102e12e858308154dc61e4849a9fdb08347f6536f841e15b29acc4df26b14ca61be932907014db62de869896ab0c9c5aa47538ea612129b5c6670a794da6026802b03be04529b3c0cd20b94d96070812d01f54d8e2da86028e9f00d43a786d9000a0dca9b0c5870b2a09129afc091011e167a9aec28300554d6e066843096ab09dc9798b550539057e0af802aa00304e4800535987560f9c92ad25506e542ce34390b2a6af0cb4177903b20f241ca9aad0711e7e4d4e0ac81551f054d4606580a8a69f09942f3534d8a161424316862308da4d2e1dc8398a4c316dc9305349a27616fc3108698a68f1ffc3515345896e12e422284d8a687335422a8ccca68307040d7418da67a06328fcc5a323f14cfe22284d109654cf638287fca67718dc84c4f1d842e3c72767ccd51daa100c76753398bae14da8d9c12123654cde2348116a66b04ec164811489133ee43bf8488a667009c1cb53318a2629c24dac66d052e26d28dbc0f5236d4cbe1f6932b80fe4caa996c07700e6067a995c0b3012d4ca62dc8522a64f08bc2cf41d183460742992c3bb00f94c8e27a819ea41313bc24842438486163c12646fd821e1bf41c8475586be46e43aa8376a34f00940f081e305164822243c487234e1dea92ad25509094c860a48302a63f0f0c1c0531d877a0e6a98dc0c901554c6692c81c8a62f05241e48496a62b0ef41cb531386c20edc1be52f9817e4be2988c081012d4c3e8f78116a61b0b4416a8632a6170eec1cb530987ce0dca983c0e5022d4c1616582c50c654c0e1088304a38b011c8e253018026006403e52ff8022005c03e51af8dc246ba97ec07100ea126a92bc3c524ad4bee023835f21010aae10885688547041415182ab0c6546a609491a889270f1409e845f092546ae1e191aa8db700c436d52f987d2025a8a2c13d228110761d580b907d201fc8a2841ca5ef0f1427c8438a5eb0e8c1af838f06e61b7c3ad52f3864e1f12978c6370d214bbe32c82e51fde1a72806c3650705402e806900b14fa130c512500da01a402a976c0e123994bae070829701f901761e1805ca5d304f422f8116a5cf01141d4852b0dae4b9638981d4a5c700a4012838100f20412970c0290391404e09680fb2026121296fc46501e2045a96ec0ed1ed13c8603a8f20a5b708441048522a5b310dc21892d78b660ffa848c3b721214b5615583049663191432181c8964f2c9c2958b30a5a711545a84baba5a62eac1aa8bb8a5a70d441a98ba8a5a302247c152cb8b324b2a967c04b009a467a5c2c06104e12cb65968b8517720a645954b13816a2c4a966ceed0d414b2e12592ad04914b262f18b72a58f2c8c0968b74a16f16fc30e90b6a58b151c54b52c380ce018c24d52c18a0e142446988bf0a8a230a95fc6b306954af61e2849aa523142495e9290948b150c52252bd8a9a4aee2a28aa0a54f03dc7c152a5a54a2f941d58bf6a0374a9c80d8b92a5730a648b452b78bfa158a95ac13102522cd2959c03b006e092a958c0bb255f020404a52ad8a0e14348cc52ab818a02dc58952a9853226a25c3c2bb12f12cb65c38b2d05262c925c3c295052e2e1a8c0c2fd23020c0a953c1f703e22e02952c3b3075e2f72951c1a31ff503fe07f86d4a54302ec0618af2a35f1bb48d740ff8dda03fa94fd28714ed4a760658270a5370aa45625299a42e179a93cc5e324f12e565ca8bb703da2e9a5cac1fb03e22e5293dc3bb24f54a5e0a483bb09354a565988455163d4a4e03c807b06093dee2d18f7aa523141c2848aa9251f2a6c2a18aa2a51b28bc515854514514a2e175897c958f141c28482110ad201e41824ac58a0e14345fe4ac3958a2b0c2a68ac6958b15142a38ac496ab3c7c3934b2196b22d5414b8b20a513144c5b747558eaa1bea943c5070a1229cc2a28a70a50b188c31685090a160e6423952838d5e1b024c7c2ef131d49d69418b7724ea2dd2941d28309ca138c5fc528397e6))) (q (q (ReplayFast.packedGroup 6 0x272aa46c6911e4e1f92a31c2eb0ca609ec871946306b1522e03d81e2a9130534251548781821c921f9c5ad07a20fcaa42c9fb082227faa41c15d277d4016802841aa90305349df547f864a4302a3ec335218151ee0d382dca8f3069c0f1547786624302a3ac34321554fde1b793f6a8e716ec2925471850e0d0c89d53c1a78217a2a37c15d243d51b61aa8dd8a8d7151c3278670a78310349e05133850e0d0c899923ca7db0d0c9f6546985de4e12211c4f308464f3c1c047438e864542a33c2170619519619d80a123ca1e0aa31c183057d51862228632a0cf17343d94f279f523c7c793414b8222123c0a543c38676191c86590ff038e446483392db0786090c04f8f46a8bf0a2c015545d830a0d6aa2dc6690a7951662e393a4a0570c9c815545787020fe2a2ac5bd05bd514e1a783551ba1514661b83e718694e9620885e48f3b1e742f25395864e4e9294cc5a30a9a4a649ca50f98e3a1e4412b85e7039643e2a27c2e305b150fe0509441287d407610b8265203a0c22365c70d0d9551362a090fea7870a0c9e1544b8bb6198429c43118cfe1e1c3c587cf0fe61604188544987820df2a23c1530fd11dde1c687770fa5511626693d4a8870cec2e080a10f464acc0be817f038e06fc27f810121460fe41eb8f8f00ce0e02a20c33b0336040ca08543f8b8216548e892472566070c79653c3843e4f0aa1ec58d0b3a092aa1dc365286550e68d0817ca7d34fa40b05437807600dc121543182c2039c0c051e38bb614e2291d1e32862148aa1ac365286150ce86590ff28630f0c1be542f804e058288cc647223150b61218169055950ae1a98dd8987739cc1f48c3a9e7316cc79c5429a6261492981c13b2605509e33390209df33bec77c9070a84b05a412554239f261c62a10c1bf0495507e0b482a9048550761a98cb8a8370d8c1f05419995a061c6a75417850e44eaa0ac351197335640c38cb8a827370c9c3d3871aa950460508180a1570cbc855540f8306353a7d7c5c71f5d14be17581cf0a5d35166518ad9830e35124fac07300e20c0a4e5c5470bcd25fe4bf89cb05ca27d24bfc2eb12fd2b4e25a84b70c6216741904acf95b22b3c2a28ad295ab153456a540d81f2064c0c052058b464812713ce4d1c4e0d4c6db540b8b461534901879d0bcd4cd699a811502060ac2a04c3630705501e1068302a80b17242f3540386c60df218ec34d0639500602f876108354ffe2a081b10a454ff60a18104a7f7013c1ca802aa7f301ec24b508b892e494484553f7881a0fe23b8c7710f7d4fd609e8116a7e7024404283fc86d70dac22753f1867249829f7cf6908ed4fb690a85950ac914be32785c30a8e14bc83e8670a7d70fe41fe803d1f1d4fa6011844e92ff0bbc4bf53e78c9a195c53b50839f0210f484187f6a257153431c85a323ee497412f87fb22560912903c619240d42a610f90a8a7cb04ec08b53e384ca47da9f0c63d27be485c9eb53df8a9a4cea9eec6591dda3c7c34e857d1ed94f6e81d87e51e3e3bb431e85a9211e0c34307857d0d394f662d4863d0a2d4f5e2a690f09f2318c41428f910975426e32686370e921d1c3668eed21361a4299dc5c926754f569e7925f096a12dc22693d387be00aa9e8c1df035d4f3e22583dd09654f361ec80a10b820ffa878c65321e13de61ec8f78a79700ec036803900d60c0c15653c987a2130486c90aea78f460415753c580520da49c553c3837e06ba9e0c1930a014efe1409070a77b109c05091e507f2415c3d14f2d88523cb29ddc5a30a9a1e943c8920307ce17929dcc3dd07be497c015810102f54ede15691bb048605a425c53b5a3ee19341a793ac8b0b0f4c2c290f2a76716d49d8c22104894ebe11a8180a75b15348c7d18f24b94eae31c863d155d4ea694993a7842215b28fbc5c50b4649742a691f6a74b0b9472653a38652085c81d8fd11ed94e862a2903ca73f0ca434887e51e3e19647b6857d21314e7684c93818fca15f49c04f43844216d47a1539b844248529ccc1530d461a842be857b0c1a1fa27dfc2651f7d4e5e2e7854326754e56320854d272106362e980a7031a1a7290ec445243946662e0924723320922836c3d1098241b290cd2190bcd40262159008a24b47d47e89124a727150c81e52c58a9a4b129c8c2e70ca619c29bfc28720e1442e343910aa4ab0eb492a4487825a121a97dc3a325f54b9e0f892e6854705041514b8580ca2e1287ac64d21e9468e28391a2844f1a1c1135051809e41429a7c32726fd492619d9248a67716949a751a79f36469a3aac3a70ea9182e326933a8af315e4305538b8bb64e2a9c7c5c51e4940060259000a6930d049a452eb82564baa95cc1eb25714b560a092d4a71b04a407d51f383ea47ca839c64f20e5498e2dc926285bf0cfc16f46e784161b9a983c137260d124e276849280bb082c02e525789f6495a8b4c1eb22d1480e2d19202a597162496547d38b9a1f4a8c4c0b9231146160629184a2ff04ec8bf476b8caa1daa029c3b700a5477633091dca197191c8655055834e41527aac3b71ea94e2e3309084a7130c9c132937ea70f061c6595385865a099481691bea6f70d0c90a535d850a4d727eccf8f1fb20554190424d8b42093454785a30b4a2a2c9318a92a1e30bac338502b8c7640aa126c24d21e24e22126c24d140e15dc54585ab0b52) (ReplayFast.packedGroup 6 0x1e2c3e787f30b020c3aac0c4cd214d4e8603c93a0938f151c2a289c6aaff412499f45278b6e149a7efd4370d0a3f7aabcc5570a4955160388430a7bb168c90bc54d2446485c9c853a180e210ca9cfc5a5211d4e462e384150bc91ed61e787b4a5b7375c0c38cbca45f42bc91793a09e970284121446b8d06198c31984771e9604f42355207881a519288fc2170611447687f854124313ebe2d38fae9faf1a4c88e87e50e621d2478f946283a7074c7eb50e3876a3d5a1b0c4cb088a551434c41d383a6431c1b0478194fa11ec536436183a616fc87183610c6a1a623bdc32705350d863fc873304f6194c17582bd03961e3415c82fd03a616fc871869b060e498434c861906c21ae41a48e4d064e248c4d493e313590d8687885410d361b0481082eb0ef641cc4d5836115191dee4d48a8b06c30c9c9ee41d383a60ca49cf41d38ff21ccc329827b03a655fa14fc36106fd074e13d86530ff21ccc3c690e305d60afc15e81070396074c17586530572235c46d829f0c6a18e454e81c721fe492486585bb0a8250cc989867506ca11e4239862725b6481a14fc2eb21e2150487f8a9d27ae41cc55594271549074eabb84512af226c43fb8f070ff21e34399872b0ca609ec173863b27220afc15e8673076a07c409384850f021dec37691b3053e447c0e95579aaf21fe4399865304f655fe17582bf2afb043453c557b864e26c2abcca872aee2a4c90f814d1e3a2552abbc69b09ba1af2abac61120b555ce20a85e8aae310642d385e8a44b103c91254e78bae539aab7c4bf221d0b0e0228043058552762d6949caacf140c2d59566aadb0434637556b954a4e844aa55698b260ffaab3c67f0ba6085c3c955658c764e42911c6392445558e3c6938283a7068c0e95561876a1b629ccc7851e124e62aafc2eb057d55762bd84a8aab7104452b539f8ca618dc9cf55598a8e1f4a9eec2eb27ba1d1c81741d38e261c340e99073036d438e19293dd04f6194c17593830e660afc3a383590306438c3f987ff2295555e06286d4aaab050c0bc49458ba625129cfc27b273d25162e88944aaa70aa40c0555181ce4ff22adc5d70a750e4e2ad86670bae0e4c29b4f1d8ba63c72aa7c09d07b60ff2913c221244d55363338470aa97029c6605549814e444a89ec2e72279551e9bb9098a213142488455458c3211c2a91c5d70cce155c29b51e38a82072c8f14fdfaa463f7a8b3c5b322cd3e762ab85d70b5e42147ce9020a85300f401b83fe9f3b4154a1445218a424c4c7ce5109888a4422aa1c61f096555060e7873d0e660af2a9fc3b9086154f62d8864326f154ee8f7811ca23b3c1c366911d06113c8e0a68f128b07085ca98457f8b0615fc79187c6862309ec0a98310aa73151c2965537a0fa41ca8cec5d3042e4672a9ac44522c554ce30c82dcaa6317541e787b2a9330f4ca4c552f8b2a0922a96c2770c2d54ae2da8246aa5318c4a2f83dd09754f4e9e793d30965486e7768f1f2435549e0ad83df097554962a2876aa0cf16d412445058a0a419aa91c5950f054e7613b9377273a47d294bc471252e11da3e2c32b0f8954861c183caaa3f05ec0c0808502c1517e144945eaa3b48441c283bf0c05546e2ce83dd07be4acc01555198cc618caa8bc0a71979541ea8386b0aa2b13440755513888a134425d551182ba0c84a87c59d097154363269158aa1700ec01c82b4aa130bac13d901ca467198c91955078bb21b0a6a2cd451b5154162e99098aa07189c35853798bae4de2a80c64529f953fe17e8e50a6f3155c9bc8520a9fb1b042d88698a9f7054c89384a2a9f30d349a454f78ba21a7230bc67b0c2d4e7e9bb939ea59b4b343ea54f58fca3bb492e54f38cd24082a78c15d20e153be1948f04a7071cf49c146178af2185c3e787f327071fe490d45798b0215e23e2d3830f8953b619c90c0a9d70f6499f51c180ea4702a74c4250701539e2ab8602a46f1994143923d068640fc91b52d9814e42b465e516780de00f401b806925b2459aa11d42321e5539665f8d5f030e3762a23c3d3288d538e19d828104424d543d181bf1fb153862718e40a9bf0cdc9cd54dd8fbe1d341ac52dba5b64602a6dc72f0e8d53669fd9084a9af0cdc85a540d85de2d54a0691caa9ab46dc9af8160a75350f41ff4e9f9ca24ea474f54d386725346110937aa99f097c0d88242a99b0cfc93054cb84fe040c17c82b0a993176c29b540584ca5012a63c3c10709472e19382ef23964bcaa62c7910f31530613294c0a9870bbc9c454c18b9217a2293c03d0076149aa5fc19906b952f6331846ca5170bbc94551118ca6444283ad29320e952ee86386c2a973504c35794191b6d52de21390be925f0cec49754b5884e52ce2d994b187b20ff2a57c113089203daa21c0a123ca510aa56c55721fd52ae0c28cbea9530d3489d47cb82763ef21e1d0ff0bfa0f0a32fc3290cf209ec32f85710f961a427c8cf910b2e18caa51c1b10426170405094a29f230a0c7c854a7a6ba18caa52c4f32145184e2c0861306114f069e0835aa947097c123506f850241baa50c34d2155527e6ae81831b1552761e78792a937062466b54998baa1e4aa4bc3290b4a1a44a2ec7f10e9a1f9478f87ed0e3a5172a4ac1b104be084c1225493809a013c29f54918b3a091aa47d473102d517613285c928ce51748b849cb8b86)) (q (ReplayFast.packedGroup 6 0x130c85e8a2e9ef306642d495a9081e3de4517548da1ce1e148f1947f14aa0f4ca468a0f215e1f947d49481a9021292a46d1e321ce51fc3c285a90c6a0ca4a46556f842e5262a64c4a30c2a4382a3fc4bf15214fbe2608a2ea1cf1adc12c5097833206327cbc7fb22452a5e3858736949f187c30c93ef08d9096654b82590f0a19145578aa9150a17147cb909727ce16a452a8a4f0f7e3ebe7768fa6949f29544a98265149e3ebc548921d145d425e50787850c8a2abc2d488cf11a618d4a3f90989f2f096455485c50f0a19145578329212e40ea788d12312bd250e8918942952f096454b91e30f0a16a454884bf1e22295254bc2590f0a191454b8aaf14aa0ca47d3871f20752a5e12c8645141e2abc46988cf14aa3e5c54b8a2e88eb1714351425994aa2aa412c8a0f23c6439c31a861f08ea3f9485e8a8488eb439c46988cf152e2a4212ccaa923c61e142e38953014e085c1948265207611d412c52c58a861f4a3bbc65b0eed478e3228aaea1cf19145578ab1145e439c5428aa9145e295420888cf11a6187c8f184c315221334a3b93d50966283c2c6859d06520cec0df82451d2a470406c8432a3c70f3c55484110b8e1e144a980a7081256843b350e78f0a4f240a68153277e283a54bc3312a81293e4a98a55082a53023c2c6471536439c32386350c3225343c289dd0ca60bac5278a9f258a282413d95890652532439887d7152e0af48f190f0a58b191c9df92c502ba29fa962c647277e053487392c52ade28a42e08a4f153e42ac45f88bd0d5a538aab7d0e70c6a43661e890d920314b1619788bf117a130425f8a292a822a2a527c6470f0a2774310869b03a652a450447858c8e293c50495af0c8e25342e9864d258a29fc5278a090f0a22fc45e90e70c6a4264ab7869d064a2a2c3fb86cd0d1e1304aa08a28a58b191c52792c5141156bea3a8a9e949f1e14323894d21ce18d45278a9f27370ca47e44a4fa736191c527815314fd293e9cd814d0c8e2534873861f1e2628a452787670d9a0ca477b4a4f896a133452790ed15154e6e32390e7129a1e147e8c32928ce3f4497847858c8e439c2d68a290b4a2a644a686350c3e56bc3f2939b14120ca43498785153e56c435b8a8aab630ca425f819914fe3c8c39d8a4e8f0b0ca42d68a290c9a45643fb8f0722620534789878514fd4e6e32390e70b5a28a42d0894d117e22f4a3a832f277e2a7c0a6864d149e06340cc939b151556be77695af141251d4a868a9eab5f3c7c2d68a290aee0ca4a338f231de229faad6d58906521d2481755418b824e6aa1fc3bd041615b2a05c3290d254e6ea1f94e2a58b1884a7852bb869e179a947c5950d61426e84d8358a2e3117c2484799aa821e62873c6470c8a2a72841c3d32105218e326918e880f1adc323864510c6101c4e94eb995324aec5544aa1a58a4a3a4e9caab155e153454e44078c8e1adc43189d32b5a18d475c8a8315322aa42a28aa123ba133c20389509d73191c35b886313a656b431a8eb9153629fc96291dd099e101c4a64eb98c8e1adc43189d32b5a18d42a68543150a2a8c8ee84cf080e254a4e9ca5314aa15345274863ab5a1adc32386450c6a218c52b8a5314aa292c527893f0b4a4cec9f087c113a63c1c3668691226a0c949cd89fc90c71adc323886323ba158c75c48638d6e56b42c286470c6a13cc26788631292130487390ab1269439e1e9832922e22a64873815320763d8c254517186520f4c2d285c70d221fb43f287911f52179c12f886728ca288a433c43d02a612a2431c5d5080e2a0c2d28265280a029c3df90ab0e2e45c45024407852242ac4318a03080e1944507486387a6175433c821706523bc4a23873f0c22439c2d28792880f28344338a0f1412218c20345858c8e19145558a87153a171c33e85030b46255413285850426085c88b8a10880f0f4c2e3854d0b4a4f7c13280a70f861efc90c940b0ee61d9438b82f3080e4f64204825b082e4a8aad6c61f0c32133425985930d612b462a3854315a1108e85f93cd2492108a78dc1991e3556ae1328faea99f103485f45eb8b4a15349ec94cf0bd5416e25e8f77226e1a843c4860d20b556a631e868f0fce13a27ffc5b51ffd569e777914aab4b109c1fc55a385de18ec33850838ba2420aad0c6cd215d567e25f90aeab3b09941ad559b8c0616c435e52a383d64a8aaccc1a325cd4ffe31d872b0f1a465c9ff9564ab2f0bac8175015a7b240548575593a01e4ac2ac6c7910e7d3426ac6863705720c1c1a381d304f6194c17583292b12562c39887490fae0b0c15f82bd06b20d5c8788123018207b42a083b52b2a3424ac982fc9a133934684816b0306360aac9d0ff2b25565606f86daab27255c9d18a9eab1b564c0e9958d22ed564e17581d304f6194c55989572b2640747b094c9155a1cf455387330f1a0af488890f103961504a1386b914f611ec54a559383a62acc19390c713655646a4c8a58ab130ca4ac4558f87a21e4aac6c1d3218e2acaac5c63722221f5cac4cf070d9a3db42bb8690aa2341e481d54e78672544279cc6851e71459e2d794e6a07340e48b355878d0a44229e8c28927a1478617191e09f1b1a1c7c6523b8c7a48ea83dc63920f548069009072ab0b04a436d5583864e26caaa0c76921d9532613d95411ec11e1e1e284308b031984a64430f8f0e) (ReplayFast.packedGroup 6 0x1b1c3228ab304b218d431090191dee130419492171511488e3f2903a9eb719447ad5217a9e2284a791c5c71e4542162eb9084a21b0ef41cc51058c9e173c29645838cfe160a85ec34b05b53f26363878504b23f2488290bd221a3ddc26083d1215e1f947d491f7894a05340a993bf142544362a28aa6a20b1e1412c85450d8e2a9c85e8f770f0a3f242d486c704b2140c30f8a890cf21c345098a5906524bc43f2858312ad43d61948a12a17b43d43c282590a8a150436386470c322a9c2eb853700a642f421390b0a1eb1e1412c854d0d8e2ab27e4c6c70c8a2aca7bbc6c714661ece3d98a271f9227dc3c290f50b52096435b8a2d0a9a0ca497887ed0f224cec49d47b3a1ea3f243c2864509ba27dc3d9900b144a42bc0a987e51f523dda3d9cfc913ee096487a87850b52176c31a87b31446194423d8a21242e28b40cc832925e21b343a487950fae0d6c275866f04be10342a093628f67187c7e489f70f0a43d42d482590a061344510830d8cf20ca497887e512763f4410b85d5029a0c343d950f58c8a28c2873d15b2a2d3f263228a310d8e19147e48a330f76402c2039093868609643c2893b13a24f8435b8a2c9f933f243638a329f933f24a418a249f93176c12c87850c3a3f241a1893b13a24f8451690af0fca16d479f93bf1f520f340a684a49f9342bc3f28fa91eee05348444f77a3c61292791c54d27492af63c892ba94d713e427e8df294c33ed416e4963944243ac52647dbaab628c23e8c0a1287a428a3ddc61f0e191ede2eb94270a6e072c535470d82ba543c83746c784b219343c2870d0d8e0ca43dd46c784b21c343c285a90d8e3f24326869b0cf6140c31a861d0c36281c43288690f6e0c943e88a0d0b6a452c88787fb0f4a1da49de89f71eee28144fe85d1293a084c4b1825f1e0624d41a580a70fb6552c0e585f109ee4f0c9dc859e92c71e1431a85a9277a27dc4fe83cf0b6a096430c824503624f6428c85410a8a0f9c50584050bae424a3e8c5a924ba17142a687fb0fee1e943c886cd24064f642f285e7215e0dbc1f381b1081a097c4fb91bb0b820fda3ddd10d20751ede12c87850b52193431a90990eb7174c49a470d8c8a1b1c508825911aa236432687850c8e0a4431a875b1556274c92e85a3157a47dc9d68f7b0ff61fdc09983b103f203143d28f070dae145c38687bb069e1edc13e83088eb7191412c86c7142219343c289550d421fe43c6875b12c62a942a2864504b228440e989e50c9a1a6c31a86210c321f424b1c64504b21b1c50889550eb6193435087f90f1a074c4f2861920421504326869b0c6a18843e8c34b289e19c23adc64d0fa11b1e79182591f921934350875b21ce1b1a3adc32f0c8a236c46b954115251b1e3fb8f930ff61da43228f230f0a096487a8221065e298455585b5277e053446a88d90cf6140c30e8a310b56258c55285d71e7e05741e68a870f2612a4220844312aa085410c86c714ae1d6c8824a61a4ba171489587fb0b824eec518496384b219144b187fd0e0a1fe43c687fb0f5a1e1431a854514c243c44f250f58c8a3c8c12c878512c61fec3fc87f70ffa1eb4399878d1f261c1487a89e512aa4f8c5558a61154a175c322861d277e16d40a68f3f079a12940ae8a8694c3191412c878512aa188430c952520e6072c17182dd020e4efc0a68a610321444e8798a56a1eb191412c8fc9152619343c286350c3e18649eb90f505d643c4555847920e61504552902103960af41608615020e55f423884cb14ae3f0c54350e78c8a2512791d0e71e4544161e980a721ca12a4889843d088244128c5c5c50ba62542873c62129e21e1431a825912c61fdc366903b276a1fe43c687fb0f4a1a6c322918b21ce1af28c5c33104b2193434d87850c6a188454193bf044216d40aa81592952462c33893d905c606c4a1282aca31716d445988af04b21e1430e86190a82151454085d720423cfc29b81df06ce00aa873c7850c6a09644b187f70d9a40ec9da87fb0f4a16a426090e7066208843d193bd0076232caa050e78f0a16a412c89630ff61e943fb86cd0c6a40ec9da90e70ffa1c14326869b0a0642ac9df893b069a0ae48c591e387a628828c5c14d110621fc7c9867b05fe12a410a8219087a110422186c70df228840c680a7032a043c0c850e78ba2288419887850c6a4ef452950bd8c8a1af27e4c6452aed3de634d86bc9e47096432687850c6a16a48874abd8c9a49748b5922294d70e1c9b947d183961f44530c0a714ad258e8a5825889770ca481d430d879a12ea12cc78523c616a412c863512c60c343fd87f70f4a1b3481d90af064a51fc9de93ee861b0c344a1cfa71285258e4b18a8494771f947768f1092c7258c50788d3119e51da186c30d1561258e186896314762ac2523c6a30d4215f48c54a3ba3c60ca49cc8a8492c7254c8f18785065240ec3f28f1f061a16a433c85030c6a187c10b8fc928ce05347898a472a6229aa186c78523c6439c7bc830d065240ec3f289631e3e3de4873830d0f0a478ca468abd065216a433c85030c3e085ca33814d1e2628eca988a60861b523454291e30f0a3de4194903b0fde1b3c3f28f1f04b2176430f861d217a3ce41098f23061942f651784c31e3629527bccf7913fe5234a418a5e9ef3523487382590bb21e148f1861f0c3a2a145488a0f1ef2)))) (q (q (q (ReplayFast.packedGroup 6 0xca4ac545eb8e5e17ac53e46c5a8c6276a2f5c72f149a252c39782c1140e1e1420382590c3e175410b85a90cf2140c1948fd1207605343f6949d1e26289a1b8c3710d8915ee3eb86cd0975141620382590e5e1e1416086450a0a1b7452686450f0a096416084070e5e141436e89fd0c6a19143c282590582101c39785050dba15342d486c70bd6402c85787ed0fd61f943d287ad0f221e347d492031eb615ec2f2841912761ecc51592f5220917ae322878504b20b04203872f0a0a1b742f5457b8af617247e689488bd715342e0833b01421e4c85787ed0f4a1e4490193d90bd60dbc0d8840d287a0fea3c9c4bf14951b762a685a90dba4e443e187c10ee61b3490193d9215e40ec1b781b120160c9405085c127511b762e3854d0b5219e42818a7d140e252c1e987bb042e0bfc36e8a270f821dcc05085e527ee480a282c40704b21e142a685a90f261ed42e385050f8e1fb43c887968f8f101c25d87848a0b1e1412c84070e5e1e4c3da87bb0a9a16a433c86c7144e24ec3d98a2b2722085c32787bf0a0a4f741e6847b267e288a3ddc5a90d963c8c4a587c10d9a43aa3dac40704b21e142a6872f0b521ed41f18a4d127e258c20c85c924591ed651082590f0a153439786c70c6a0f6452687b50f861e347ad933f14911ed612c87850a9a101c2d4893f0b921e5ea6785e48f27101c12c87850e5e0b043638635140e24d49ef854d0f861f043c686cd1eb6416450194eb13ed1cbe3c284070b520b0436382590c6a187c39787930f6a21a44328a052b02133435b89f7141a153479187970f864bc43b9878d064a4f649eb84b30362273c9ea943d23764f0c0ed8f708f6b1e4c12c84070f0a16a4363832925e21e5c3da86b715051ed612c86c7080e0ca43c285a925e21f943cb872f0a06187cac086b7145a160c4a847978fda1e443c98259080e1cbc3c285a90d8e187c9ef8f231292560449d47938e5e0f4c12c84070f0a16a433c82c10d8e140c31a8793126a17543cb8a0d0a9a4f7c13287c30f823dfc3b986cd05fe13049ec92f1042627dc0d883250f451e4e2d486790a060ca497887ed2ade1e4c35b89508f27140c33c85a906524bc43f6956f0f221e941e9854d0b8e3c8c9ec85e70f26528c49d472f8d8e1cbc35b8a528e5f1e1420385a904b21cbc19492f10fda1e449ef893e8e5f0b044fe46cb8a06160c3df8f22880f101c36386b70d951c36254835328451b2e32289550582284410b87850c8e2aac4e985a304ca50143df87172225186e13285c92431087690287d70faa3c1c3e6872f0f8e110422182bd043a086c3659168880f191452b84070c8a0b0450887850c3e2554549867f042e029c2ea861b14621c0c8538a868e0706642c2461b8a0616ac3da8e10880f191454982c11422101c5438a57033225542c2c15307a63ca43818f931e0e128e25486151e1d101e12c864515261b1c268849114f2066423d86af0c8a295c6eb90e712a90b063dd86c704b21e1431a83310582161430d840706864f2c25190af101a2524409870c901b161431a878504b21b1c20383430c36128c85782c106624f2c9f089d910a21c32203c61b05821b1c2c282590f0a186488b84070b1e16542ce90af0d621fb43f284cf09e61e943c88fa924060dbc1fb93df1292251c7f1893a8c3742ac16086c7101a2a0c46588c70b0a0cc43c293bf2a82186a386c4c10e19203616087978d6e1b1a386d5412125186e0a693c92125161616086c70d6e1e143228aab0b46191c4e986c712aa096431a94050f861e349eb89e50686161452b44a38a9a1fb43f587910f1a4cec9eb893085830b0432286c285831b1c3c286450bb20b0454388b3115e252453e85b529c6402c51290af0fda120e3b490ed14950b0636385d90c8a0b0480585b3090612fc45d88b729c5120e32282c1201616cc36385d911ae236ca7142c18d8e0cc412c864505822a4c251848314f1128e0cc8651231a11ec84e87970f2a1dd47c98fb7094627940a6915489071b1c322848328ea2792241c6c70c8a186446d88d70bb209643c2861d0c360ae417584830b6a4efc79f935f29c605541f0802929b1120e55295372ad5120685787ef0d9e427a160c785215e1f947d482c1090229341e9948089031b1ca3a86c70bb20cc43c293cb14e61b1c3c28259215e1fc43a687ef0d9e1fac3c6863505d643c42a085d9033252fc274825f081a180c357858f222d0b0636385d904b21e1485787f10e9a1fbc36787eb0f1a177c31a923d0e1a0b04408880d126206647ea82eb21e213a42408483297e154c062872485831b1c2ec8331247a4f2c3c282c114e721442da93bf29c605349e489d08583096438686190f0a42bc3f287010fd61e3431a861f05d648bc87891110a8211e423d82c114e64efc2388199029a3fc2160c2590ca61e1485787eb0e6616a431a861f0c3240840e582bd05821854083923508e22922386c6c70bb248f43c28259215e1fac3c686470c6a18644ed894b245e43c454685410b02408402990551bc51b1e36391f714661e143228ab30b5219e47e485030c6a187c19d870d0fda1e949ec851503620dbc3d193cd12ae084cac88a888e1b0cec46f88dd215e40ec1948a130e1a550454484bf152947de3c286c70c8a2acc2d48503242e1f947d48a59079e255c2c18a130f762a2426091f6a42f) (ReplayFast.packedGroup 6 0x4d3a43dcab31122265492d90e716b2141c284887b04222b1c2b4806717b121ee2c8858910f6083430186bd09e6301a43dc1410b3218bc8c3830517a60ca45ec887b02d20c825ecc037013604047c14b5996b22f64192899505c623e25ecc891006e496c87385910c5e162430e8bd3065a0ca44c282b5046a180c5db86bd09fe0d4c5bf49858b22165c3178589130a21349aa4b59932a0b8c5ac832511f3141c28488f896b3265492d82e30c5e141c284861d158e0ad40d88a9f154e400c55848919122496c5ac834b17b12d664488507132a2d6488982a50b12166412491558a124ada47cca9f154e2ac447c903aa22722445ac85990b120cec1254b59932a439c31185990c5e1624562824724063ef409d834b05c122464488193132a16642c48b59065e554c1255003a4024f625acc335259523e683c907291230cd48018995028a18bc2cc832124b6439c2cb858902ba092c12492b316b23f4c9a98c031f0a247447c84c11121400e31785990642265492d858916fe092c5acc5070a1200ec9a9806705552c86152824893832d5c5ac835516a52656889900322aa4b3c317861d264a0acc9bb8037230249ac59089cd13820284260899496434554889900317564b3c992937702da00dc8c08b21066a2a240a98a12a6af193c9ab5377a2aa400c9b9c5990b12091a992cbab0b32162496cc175048d400e889925b21ce400c96c85fd16fd4b6696c83510bfa2f1a801c33520054bd61e487c6a2bf08047cd51138a121434889926722bd4b662fe8bd2a2bf4b3c31185910b2e1664317858905b2457c1a592b326a9457e0b3937f0695444e8af90e70c4618bc35e92d125b20b6416e92f5221a444a97ac5990c5e48e4076832106954b6635e90e7231e4b42937c07500e61f1a8afd1550b3216240b98246a2ab496c8739155255a4a04937515580764b3c31185910b2e18bc2c49155040e3e6c8af82d8a2ab18bc30e833b056216642c49154a4df1af49378b7f25a316442c484ff0c0547fe27d91fe9fe700ec1038ff288c31424285846107354b265c0851317394aee2c885970c5e16249aa5003a1ce188c317826d1f36400a944c3bf24f9496e2838a9f0a122a9c2a28ab0a05b40b481d5217a6a60c82903c5090a1a499c8cf5205a5122d92901c5990b12091c1368f9a9023165c2c48810a30314342859180a3ef09dc195829aa337162430e81730d31463e1028f9aa21b1424285910ca303497c7e2515fa6aa0d2a8aac24902de2eae5d58b6d16d60d3c5b451138c4618b427b84fd08d944465bf92c916d1442619882aea20b2e442898be0a2032dbc5778b5d017604a4ac94007825202ec36c8fb90dc61bc404a80072719439e85b86baa14303b4968509f878e1f1a84ec3c52012126a849c02903be0e62153c2a705f53c56a2f8f14a04b186430f88a29da33b6466b84031da13fc6331844511453f8e2e8925a9f93176c33094929f6f018c03384969bd7061c6f584031be12af67cc86370b4a1714326925d231e2af43fd4f998b4a53d49784f918cb2409a451c04b009e11da450c8a3114200aa7c0c04f088a1a1431991090a163e0c037839887ab0f542544f7781ca44027b0c04f26493d2e2ce858f28513ca609d914084b7066478c425584b615f412a470d8b0a0f4c10b81530e1a511a12bc5cf04ad1a7e2e9869e9bc716fc19b822122be1a626a6c4c1203132ae9e8851b0a7129ce0c28cc08ed73e7c7c3876a92c71cac9c1465b87720e6a298c65b0a61235e0a786850b2e0f7ca5348af829e1a1422284d10cc63e44a8948978bb6077c9ba4893842e43cc8128ef0902302741ff480d8a0616a47cc903a8f9b4bccac694048f8f142428385688d3f1a7c3e3860923351f1e34e86050d3d1eee2d286908f6b14fc29c83672629095e7b081cf204a095a3cbccb71b8e061c6ab4793855e1e1610191808e5f053c15a82b10412435a380ccab030e3532363ceed1f5210f4aae8f808a63173429844a587a61292322c0850055186e85084a48bd71a14a3045058bbe1b0225dc6150c1a181c1948481a6ee551c9c0869088171f943484407829e00ec01c82b286e350fc29f430d821a34da160c5d9068a48ca12cc2eb04b109f62ea80a7081509662d1854d0c35063ea2180a109fe05f20a8c0452545053e0a7872f0f0a101c2d482c104b2054450381531fa2252a0a8c4070f0a09640a784bf215e1fbc36787e51f520b040a884811faa0664501847913fa24d43f287010fda1da430f8619014e063a0a8c4bf02a653220a7c785080e17ac282879709761fbc367872f0c8a053c5258a2520163c6a0a7c7970a0a096420385eb0fda1f943f887a51e3e1d341868a21065206641ad835905c60bc4179893f04be14142038329112e224c12c87850b5218d430f82171fa2098c184814f02a209f419d93b703624f6428c855106e10c363f5878d0fca1e5c2828259080e17ac3c285a90d8e140c31a861f0f26160c1868f77145613442a28f5b14451e4e49d81990f251e5e2828259080e17ac3c28329033240ec3f687ef0fe21e94367874d06b20d6c12f87970cda4f640d887b386763d2a3cbc199240e13aa282c259080e17ac282872f05821b1c3c2861f0c3a283450289fd0bb206643c989f71e721e5c9198491140611ec96c89348f2f1abc85347938b52130c20795a88dbb)) (q (ReplayFast.packedGroup 6 0x75c384812d02422f7c5a383c51e7a40045ce8209152e2e224f3cb6f16ba1be68d08bd48717075c384803107162e74022884d13ce2eb40f68ad716de04a45668251161a46847be8ad707162e744f38bad03da011437c803122013df64f38bad07162e74018804503ae1c2442681ed15ae2dbc0948acd04a241a45864acd97ba2b3437c872497ab06145864b9987da026256bc1d70e120e2c5ce884d0dda1b842cb858917322bbc0b28b5d23362f841fb8fc526ca2b5c8054b9981262eec04c49e783ae1c241c58b9d109a1b845cc8b0d13ce2bbc5e4c07f0129279e5cc8b0d13ce05b45ae8173030a2dba4f3c23517120e2c5ce81d70e12279a5ccc1d70e120e2c5ce884d0dda01245dc8b8917322dbc0948bc9006e020c7c180dd046e2f2c14c80fc97930e2c5ce81d70e1221345dc8b9916de1b84577911b177726545f04bb98092075c370803b158a08d41488aef235e4abc0908b5d21422d1a5ccc1d70e120e2c5ce8b89152e279c57781d70e120e2c5ce884d0dc2059c5ae8be1132a4c4254bc17313cf4ae45e5484d97ba031405f80c3175a2bbc5b78173046a2f2c95c8b888df30e844f341d783ae0e2e1018f9a83af0e2c5778037173a075c5a381210df200c40228a970daa03e4316862f109a2eb406080b716de2c34024808302ca4a9a54bc5090a160e844f38b5917ca0ea449cc39917b50e2e5ce81d7168e048437c80450062188c31786290a12187454b838b00f205240a28bdf16de02ec36a83a7250a24e254bc07501621b544f380cd01ae2ee24f3c5070a122e621c5cb9d03ae2d1c09086f9008a00c41c58bad13ce2f8a1c5c1d7109a2d1a0ebc1d7152e2eb20ebc1d7016202f405b89cc83af2e740f68bd503ae2e7402280310a0e14245dd86d507420e2a5ddc599025a2f7c96e834520de0bf25ccc2ab25492b3628385090bbe178c2b18be4952f04eca0381d783ae287e1648bd48e1f11a41cf46f983da07c45d68acd17c90e2e5db82ab17c9075e15c8b9d008a1c3c37c80310c4618bc31485090c3a2d1c09080df021e11444268bad03da2f8c5cc89e700ea02c454b90510daa2c345ed82510716075a4f3ca1f13ce2ee6586818716dd2e6609080df021e1144311862f0c52142430e8079029241445ef91b917b52a5e311862f0c52142430e8075016203348288bb90da9287e4f38b6f030641745ae49e7833e13c427a8bdf17ba0ec4aab484d909a3c0c586484d830e2dbc5f1814501aa13dc0cf4737808a07c436a42f5808a010c5ce82cd168d06d60da82b9143e2f54009801925760d120dac1b5159a2e645f2866d109a2f7a0dac7371712068c0f789e705ea2a5c0da473783de01141038235255a2bbc14882f50e6e00bc06a82710bfa18045ee92a5017e3ee25dccbdd074a2f6a5dbc3a117260ea4230c46117b52e6e317861d04660ac495649e785224ab45c4829713cd2e665668be50cda2b5e27e8bde959b141c8aa4a1f85720aec8668b4693cf0a4c597817117952736586916f15dd27260b98bca92e70d545d64939a0a22f6a497c0b501822c1a48dc205213d150e2a2854315510bee17d8183030a2bfa486c5e71efa1eea43dcb2b06aa2ca20e6c87b039a279a42fc5090a1a08040f2484d828e3f4a413c9c916d50bee59e81891601022601c850d0a160224073802a839b073419a82fa839b217c43d82fb039a0d1c5dd82e5125d101e284850d040a079217dc2fb179207345dc8407104e21348199200909b21ec0e6884d1772101c4259200909b18bc5dc85090c3a2432413c87b0691101e025804d17310bee0e68507080e0bec00c8063208621340828b2c85f7101c85b82fb123627341939201143d0bee19682fa880f217c413862f10be1664203832112e60ca449c49738c3a162434c885f12e5101e30e8589080e1a644b949c9a4ee2d9a203c1cd0c5e101c19493531271243615782b11e5e3ddc5cc485f90f6142428681e710be0d1c5cd81cf21ce24345e48329216e2b5a486c5090a1a21ec0f3885f068e2e6c0e781cd17760b944e4890d067e2b5a486c50910f614340f3885f068e2e6c28381cf159a4e8c873485f8c5e41c4284850d10f6079c5db887b0a12217c0e7890d26a52e665a282bb1731439e50581cf12712c9e5938b3a97a72f4c5b841cd839a21ec8ec927c97a72d9c2958b7e976f0d345cd4b93875e0ed45ef49858a12143492748f98a12142c1cc456997b6144c5c542fb90960ca44c241cda4b6439c2b4887b0b2216240e681490606501c03d8603054f13e424d41cd90f60a9c8b681cc854f439c2b48073041a2edc1538bd306a62dfc9688f30854f0c9485b82e311f22aca0e6c56917ca2ffc1d6803521ce177c43d85090a1a07945d38045242e49ac87a8325039a0bec1538291054a2cec5c9812d25462374058807c839b01141d680350ad20b8c43d85070a12047c0a28b7f153e2a9c4f38ab322260734a43902ca1eb142443d850d03ca15a45d3926b0b3216245e992b31566480487a526b90f6142442f52178ad22ffc873887b0d72435c5bf8c0309c22a52487ca1313ce3424558485f90be243c0e78826a40748145bf52018b3218bc90b5113954e073c4f345698a1221ec108850722da15a2801c3c926e201dc3e34bd987922b1a5acc211213d2b1e10787c690f742dc43d499595de0fb45ee489185de) (ReplayFast.packedGroup 6 0x24bc32d8b1d0a0e08d45818513006e02c428483c509262bfc5668b050a56240c7f6920716120aec4f64493816a2b0c2498b1a959b013442f8fed240d2b1602d836f0ad214ac9644ac381063f0449749958a12142c9a5465b878e196a1c7c35f071d24be49791a1132927be0fd81fd03ee27bc5d441b58a0e14240da4a978a0e14340f481f303922e4250fcb0f24f62c6a4f9cb95046a406a4f7c5990b122e0c5908ac4939b038436d49c98762106c7fb8484932b030405d8aea930b11547ab4973808e01145cf446188c22faa49cc0c3162521365468545151520365ff92d317dd1cde27f87098c021b0a37cc3ed19090f961088f4680b7016c94483e500b51bde09095948dd704e40cf465b8a0e14242ff8fce8c8b0b344c2446197f211545a543e58b2e428c283850b07050e6e35784d6849f16a431e8fa0823304e48a04081809603b4322405b80b604642778be280b7016c08c84f317c5016e5ef839b16de2f8408c84dd00b62cbc284850b17ba14041d880c301022d740448169161a2bbc4ca932b0dd21d8420d8403049e2f6c3878b4681030e6c5b786f902320e6c5b78bdd01862f7c1d8813117c2137402d8b2f15de26540408097049e1b8c5a3877d260e1144242439b823213dc5f1411980b62cbc08c80e5026e0f941cd848b00722f848c084608917188c316845f8096013c239439b87ca2f8c22f8119968e0e6c5f0805b165e165c31681630972165c2c4861d0231118601c85891f06041440882df2015101e8c98aa483af075c54843e580b62cbc9838b4707ca3f140b1839a87cb016c5978be10b2e162430e83e516de04660b7817102310f9602d8b2f260e093c5a3439b849e2dba08cc3ff02310bd6024910684a70f1424c424f80b62cbc0c1818716ba022458641d78a0e142456141b58bf6158a08cc69920150226024808881fb1424285865a80b7016c08c8bbd01f207e40fa8bad17362e2202dc05b17ba04645de812b036a2d1c06f824f15de094c07e86f103ae1c2c062884d175a2e74903885e84a704645de8297052a2e2411e8bca849f06d45a380df0086016c5ee8119177a04ac07c803115b616442838589017e075c07e8291052e0a545c48b9b056e4a045d68b9d233e2f949528603216e0aec2f18c8513de1c944f983e504a6093c40641d781be010c5ee8119177a04ac01885090a161bac37886f71f720e8495283a517b60e6c228810f05720aec2038b9c836b016c5ee8119177a04ac018804b036a075c37882f508c22c3402086d50dc2122c5c4829725d603f45ae80dd0e121916286850b006e1912245c05b17ba0bd401881b502322ef40958461161a010436a86e103ae1bc4025850d0a1600ec245829101fa0374070802b16ba0214384caef17764caa245c11901f22e6c5d68041177a04ac0188507056e4a045ce927917c9118602d8bdd05ea075c37881b5009604645de812b0062141c2308bad09162e2401d90a116ba038407e8291052a0adc9408bcb173a2f9411e873715de1b844f3448b83ae1bc402d8bdd05ea06d408c8bbd025600c414b80fd0006002c7fd446182322ef407c8b9b17124bac82f8b5c85eb02c405c80bf1399075e02d8bdd0e16075c062884d175a457c5ce41d780b62f740da8119177a04ac0188fb9008a2e740eb807b1f35075e018805b17ba06d408c8bbd02563ee402388f917b506d61d083b1074a11845ef405b823203e4317861d00b60cec158405b82322ef40da8b6f12e6016c5ae80e102322ef409581d701fa1bc438580f917362e24284850d24ce45a45ce41b582322ef409580d705ea06d45ce885f240e04e41c5c4ff033d0bd602d8b5d01c204645de812b03ae03f437886e5175a0bd44f38aee85eb2eb408c8bbd02e60d3c5e541d780b62d7408c8bbd03ae04ac07c80310a0e1424286850b052e0a545c48bcb17360724940823d175a01ec5f28aef017a4abc37191c51271016e08c80f90c5e187417a805b05660e2c965405b80b62dbc17a811901f216642c48b9b02ce09221c5c05b15ad0bd602d816516dd016e02d80b51391016e08c8bbd025600c4284850d06a20d545e58bad046605b49338b8915de2e7414b81a300b605420ebc5070a1207a40fe81f917ca2eb42ff83c70acd046608c8acd175a1c245b780c102520bd41c580310a0e14247998be503f6075c5a38bb71f721dfc50f8bdf17c213845468a8b0a8a122a50fc38b03ae2d1c09d92bc83af075c37691b2823313745668bad0e122dbc060812905ea0e2c01885091e6613e45f28bdf03f62e4caca8f570db62d1c22880dd0276287c08c4709959a2eb4384838b03ae1b840b28aef017a2a5a566c70903ae1bb45668aef006e021411a816d17122f2c14c816516de04a407e80dd01be3e0c0258b46959b075c3708bd5159a2f245864acd97aa2b3438481d717723cdc5b78129235d3cde317861d028a3cdc7de4bd58716036438480b320ba2c32566c70905222b145c4829917962b3405d8ad782ce2dba566c38b0e12075c3708a97812a01fc4e4d36716191c260eb86e116ba1c2457789e713922eb24f3c0bd255d27264e48b6f071605145ae81d70dda3f4c27d936517bd27265ae870915de075c37092b08e132d7438489e685eb011417a898517391c2638489c901c2075c37680fd05220a645628b888e1305141c580d3006e))) (q (q (ReplayFast.packedGroup 6 0x18740058055167a05bc0b28173163e03dc5a282f515fe02dc0498b4116a208d459f8f3504a5024e02a80b9016e2d2432d8b4080b32ed405b8b1680af074c4c040558016124c058805502de015c5b980b922de2c0202bc493001601540b7805702d22d4c17d8507046a016c1b7816f0cb6480c31781690b3205d41908b6d0b12187434c850922be0bd44ca8bd30202282c4e2832b1595015e0058055092605bc0ba8b69016e03145808b7305ea265408085990b120914311862f0a0e142494d82b725020b744138bd313bd0156005849300aa05940b6805716d202dc8d08b0080af124c5b68b230016016c1b7862f0a0e187411a805916ca0ad41e38b0080ab002c249862d0c5e03dc17a86fd0c5a18bc07b8057001600dc02a80b10b2e18740b9919b0972024c05c80b701fa13ec1e283f3046a196c5668f3509e206245b044f180b60dbc284840720160f8c4088f83009e2c9c027805b01be473441b8bcd05322e2a1f9c18916ad024e31685970972016c8cd82f500aa2bf458b80df012608d458392ab09f6402c1f191cd143d024e17a8173161600dc317850d0a16187479a84f080af002c01b862d0c5e1434285861d00ae08d402c83f301ee1d4c0b98f3501262bf458584f196060a6441b809b0055024e317800b00ae01641f9875302e618b42cb84b90c3a141c11a8f352336016c05c80fd0cb6024c5ff8b35171e2f3c129c513255103f60c48b5e8127002c283823500b6024c27880fd0cb6094c592929526622cea129c05b06de141c1298bef179a2e2c2b492a884a7037c22a82528ea7124c37ec2fb16a50fce283823500b60dbc30e84930c5e05940b68b2316ca2c045b682b5078f0a6405c89a916e6196c9014059801602c4316862f05ea417407b40578c5a18740058093092618bc2c4805716d22dd459180b7018a037c5808b73132a0bd42788b7101ee055c22a816d0d32094a02bc00b0b2e18b43178165233612e407b82f500ae016458a845507e5016622880b9016e2ec45d980fd08aa2eba02bc059078e0fcc05c80b7176213c402b43f3960e2c3c48192aa878f18b4005809300b2188c1c3847300ae02dc57e80df162a031412942f5806e143428582f484a7015402c805b0a0e47345389013090e29e453684bd0b5618e4347876307e5015e5d98b29176a037c8098a79097e29b2005c253017a1d4c49784f101fa002c5d78b411766115402d836f0b2e16241ff89391769002e497875309e203f41e382530166124c058805b06de141c284865b136a002c15c885f1e622cf45808b7516fe2f4c5b884551576481482e8233253605da005d15f136a24bc32d875309e203f41e3849300aa016402b80b100b627c47988b7516ce2f4c5b8835f08aa0e4437e875f00164b924f8c9b5078e124c0588f31167926d6497865b0ea613c407e83c70926481c42f89b5146a2dac2848b7516fe2f4c33689f0946b42dc39b49b5a40e217c41389b51fa513c6311862d09e211ca4dad20710be196c03c813f250a2e6c07e8a35158618bc283861d16a22c7c59f8b43136a4782561cac3174e0aec5e34ac3821a4a7a51ac62f0c3a0acc283850913ba277c4bc8ac524e524be1e38253017a02fc24980b10c5e18745b98b491762457c5d08f31177e481c15d819f027e2ccc5cd82b3171a0a5c4bc47538ea6094c05f849316e6051c1e3892e8ea702c41e391d30ea526d602d836f0a264b2493682bb167d1d4e1e283c704a602f424980b116d2180421b43c784a6124c1e3875309f613b45bd4753817e124c27e8b72878f094c05f84930c4618b41e3847308e2265427b8b72878f094c05e849300b60f1c4da8ac3146a1d4c59e84f5169a24e45a54a3580b614245ba8bb309ea196c8af8b4d17f22e8c1f88a349587016c1b789ed8b2e16241ff475389ba02f4249805500b2016c27f8b6916e2196c8af835f08aa2f4c3a98390936b0f1c12980bf00b60dbc2cb858907f62d245f38bf108aa016c5f9893987e2288a1e3c5090a160e7a129cae104a62be42498ae5016213d457980b915ba41741e38ae2920703f4278c3b92509094e1298af10a12142c1cf825315e22b842498ae500b60dbc31185970c5e162430e83c715c6059c1ff8af70d32402c0ab815b1f010f1e0588189015a2b72129c90300b60d7c570849315ca015457c825315e60314575915f15d224e41e384dd09e22bdc57a83e708aa495249ccadf15c218bc30e814517362bb49038ae705660a5c5c343c7892624bc572425395f2124c572825315ba240c02a8059078e0f8c5708adf01be473402d43c789ea2b8456f80df070e188c316935b24ae0f1c57a847315f61154943848684a72be44818ae109262b9405880b9016e2bcc57584f504a6067c32d8afb15be18bc30e8079028a051c9428b9b15da0acc57a89b515cd094e05c8af315f2124c57284f508a2115457a814704a5240e570849315ca240c22a8af915ea13c42498ae5027e24be058819e9207016c1af890315e62be42498ae5027e0154058805b15ee4d6481a8af49207124c57280b1027e4c8c57c4493892602ec05a8add1fd24a82249c493127202c48b744938a1a24bc2849267016a2b0c2498995161e016c497865b163a08d4581851301622c142958903041a18041384903962a2c742838509161219b45644493816a2b0c4ca8b0f00b6) (ReplayFast.packedGroup 6 0x18dc31f89ae80db3a8c65f84031d5501ae1d583b31d7d01a61288e1c807b053c884403b829e0a1415a40398b7e00de121824903520722016c0031e5a428a00acdbd1916100c6dd4013a4ce0b72008c02307b6553c93883fe800f00d41f483ab2101000e5618007110201a4036800304e200dc01d85c11e96091a003c8950006004440e84110b8e0a7c41085ad079e01a403783e30866001c0098015007601b401c802d0fda1da43c884050bca0e1c2a080950b02078c40c852b1c0100e601e80130076383c01c8d1b052e01ac731402d8b5a18fc348868f07e200b204ac03b007a1504289948e80230044001829f122216b4009912510e201a4001806d04e227c2008c06900de000c1f18433002202ac01d8411012a029c64c409580060254034803900da09c41328d04812b004c001806900da0a5c035827104ca38a2035c06b00da0c12016c039006e00ec6098299184d004e0018841100a0994034806d04e20bec42580110156004c41880a70d5e329a009c805002201a405580031082099403682711946029c4184003906a000c003c2fb11b9000e036806b060a0fec467832d0c7e0bbc00985a920761fb43f587f10f4a1cac3c6874d04f2150433893d90a2a19dc307865103660eb414e86b70bfa17ec1ac812d005a000c01b802d185630dc06084e510063d5a001c0bb000e0004001809522a64e3213cc6b705de004c196903b0fd61e34395863f00d601a401c8037005a004401d803d0156067c80f82791c1230fc7348d11196a19dc0d98041075a001a13cc2ef007200dc016803d0aa6154413c8d0b186a32bc09480bb008201fc80842798aa2154c17780390076144c5f68cfd192e302c13c812900821b6a009c03b007a107444582ef065a1adc47d881700d601a400980110156067c0cc8db706b21abc3a494131e0e0454979834310dd107635b88b7101e0bbc2ef806b00d200dc008803d0156067c0cc8db9183e322c2fd80a7083a36f21fdc29f122a0bbc4108a4710ee0c9c9798f1f0e8e0a7c35b88ff06b10a7e1a0829f00d200dc01d806d0d6609c412143c78b461b2a12bc21704ad0a7e17d8825039a01a401b803b00da16fc1a09437287a097c13885f11e7e0a7c43c89191122212a19ec1cf0a61015602a8cc685f7219419e82fb078e20244da43c780d201b41fd827110ca00ec7c442fb867a01a403683fb04e22194407869f00764f8c17d8f890a4d0bee407833d27c621941e3869f03a6530c27d82fb10790cf61fd8aa908ea2194034806d07f609c401d833d1f1221ca19ec3fb101e21943fb8f0725e60cf442249b58c9a0fec4078039006e21c44208277105a456419287f71e0e3c3c0a6817e90cb0fec34d86ba908f053c78b482d84ee4672404c33f053d0fee407869f1012211c2d883fb2566088443243fb8d3e203c40488470b6250dc01b803b287a0a7c1e3803d136a20f4422864d22b21fec30083fb105a559c1e78830936b203c2e992f3118f1fcc9a34847922a50dc2da825f25660a7c1108847112221da404c69f068224542da8325101e1a7c01b803b0c9a202443b8221065e091c423915904be0bbc7f748098c9a0c94407869f233a09dc19d8846867b01a4036833d101120ae1958aba8d3f1a7c2d285c50bbe231c467864d10564262463c637119d23061948aba917b1b343dd482b864a01a4036880984e250da34fc69f118d201e23c8ef28d3f00e401d882b029e40a4415803d219616d440485ad117a1a7c403886f0ba618f484c864d10e51a7e40485ad067600f486592b3136a084c34f8816917b0ca4432482b901216b440788bd273616d4460832525660884196882a918322f440785d3101216b484c864d148e21ca45ec63f1069202656188c7110216d401d803d101216a441a863f117a149451a88cf0a8223043268f9f0ff21e341778670901320d401b803b0c7e2b1440487f70d9a1a44192943d20712b1632688ce95870cec14f4abb842e1a7a404d1591f4e2022523c5b5183528d601d803d2af1287e0e78f9093e30cd4a1b49df9e3e3bb452349b5807200eca1b82ad04be0b8c81649399fde1a8a497c5c50bcd1bde02186f692070f6496b488b8b5e149242fc32d2131216e021906290ab0bac1ab48278b5a41b2408c1891a750a7e14f93ca8ec709ec19486371fad1d7e6cd82991b691d4e6ba8c8d1a611bf66cf8dfc8ad304bc68645678cc64642293c86f078e21da27dc855078e216a278d0790ced0fce335814f04fe17aa1e3c6430a4d0bee19f829e85eb09dc1959546853f053c13f950a81fb0c9ca9640cd809a012c318862505c1031e9958403200902c617a8c17018e01146a191df0b8216d42dd82fb1ae203341dc80fd1ad602c444540cd818e16ec2da85c1008231d48ef829f1aca0f1c6b580cd08650f1e8ef80451a86031c2da85bb05f635c42e082f5182e02c41f4888a85f708141de85330acd0bd602091a118e903f61dc83b71ad60fa46b240cb876e0a7a063c04118ea03f406380cb00e601146a182f503c241540d6824685eb010463a80fd019234ec0658d49008a350c6b082c706aa355207ec04118ea01146a191df169e03f2058c0b10bc6352207ec0ab00460084045808d0a6a522c1cc40b18bbe01146a1804118ea080494e4093a3e6469497540559d86100c75e400b8926016c316862f0a0e)) (q (ReplayFast.packedGroup 6 0x2cbe31b940a861309dc193830891af0f7446b47e789d21f9c34a4b298c721dcc3c685170ce206c417182ae964f345414b8e0a964b01e48694b23843e4d02590c36507010836106820904852c7e58882af05060782202c32b08092c5697c83e923b52c4e02681a714692c4613f82ae88db185418540cb81964034a63846c961f1adc54844a787a2353426084a6961b085c19485c904ca169487c873f0fda2c2e88f86090f752c161948b0483ff07fca3c4b098d02175c2d8859e8abb07742ae94f2960f0cbc9df8221050244642dd81c728492c162d2945d0d292c0e33e958e960300bc01a8c4f186a19b462540d381a610ca57fd3a10a0121861988860908b21143e94afd821a3e8c79240e981d24ff257ad0eb1f8e43b2578c0e301f5279e05e81ed201e279a001c00321412bbe001935295db000c9004aeb80064602574c003213922be00188ae91af000c46b4ae780063d82572c0031e29108e001842295c7000caa04ae1800653b256fc00329b12b76001945e95b7000c9e94ad7800654a2566c003246d2b26001947c958b000ca714ac38006511255fc00327f5291e0018f2c946b000c9ea49f180064ee24e4c003201126d60018fd8930b000c924491980064da248ac00326b92446001935491ff000c86048fb8006497a47bc00324d123760018ee8919f000c88548b7800645d244ac003209d223e0018f8c844f000c113488b80063e2a440c0031dcd1fd600187f490f3000c7c7487780063e0a2b9c0030ae521ce0018f3c8057000c015407d800601f2438c12713090e3e47b88eb114e0e3c4854531839e14c2437c5d90699219604883e090c3000c900881890971a0ca8c45318a6221167c3905290833fa4aa5483d9e424bda41ac62d0c4a18ac30f953a9063176c0f1482f824e115420189c887ff05141ff4825827e3f4a0a8c03302a1200e2d18f228f6b194caaf47778cfa55ba0afc5a31005023e047815e8b9b18fc8fb45678b261ed21c7c5cd0eed002631c800883d70e8c1c7403d850200f20e8c1eb03a11106268856687ab11041ea428b851652ba410c14f299520760a790d09033053c8594817829e47ea407c14f24190abe0a782ae856b053c15a42b1829e0ac2324c14f0c9102c602180b0901313447f846e7829e1b9a403c14f247520160a7907a8b73053c99a45af8b723f7a1e1c5af0785200e2e18fbe8f93053c77247c5829e3cd23bdc2770ef51d9e31f87c48e9f1634a8d46a58cfa5262323c5af26f116de19d941e8a47191c2914527867650b2275d46d1c75025e31c93b4801319349d64007806a4bea000c3e90e9e1b8c04b80010012001a202c6cd1e0e09dc8fa857706110fbe32b848081e30b8416c80f127c90dfe0c28c7285cf199ca4941d9916612fc46d41a591be1f2485f8885117622642e882e70cf6013c026801d0092019c1f1840f079e0dfc20284eb1c22334c6648c9f162233143b3876909b20fbc1af83a305fe1fec22881a52206448c7cf839123ce0762275c40f009613ac29381991a6913ae2078405098617440c38fa70ff61ff43b486cf244a13ac23c845511b6013c02590bb1156145630c861f08e51016024804b100d0b9e45d87c905ce1a9420288330c7e16dc3fb86cd20b22012202c6a511760b9c3e48809080a20dc28a84e3101e018c03084d91005145620288bb00c6018440b84d90a2a067c6f9481785ce1f243528809106e203e22288851e26203c0a6832b1e09203e789815d10d1101640488bb0d4a0b9c3e480490096101426c8807101e42fc417480f882a013c31f90bf111a548c4448f9f22ca1fda404c8bb05ce012402584c3081e201e6b48cd100c6018402788088d4b1a941f188069013067c6f54807803a50ca402d0bf10f91a963e490bf11090c06031806110090b9e28388bb0f920124173814f299a229c1808281100e223c20783cf1046029c66986a509b2192c2f548078f920f640ae9344860322ec17394cd0a0e1f24453806300c2013c024819f0332144c6e984d907e60d22173c2e726fa245a173c8bb0f92013c02582e7114e20cc961830108f6226c22284730c4e19ac42794e703a62182180c64d06023bb42dbd12310150c063ea8ef285cf22ec7f187f90f1a1ccc32687c900c6013c02580650b6e212431d8809088a201c239866b0cce2174180890b05ce559413a8673057a14ac73584df1cd92026031804f0092019c26c88eb093211ec76745b791761f2403180610b6e1364402c4050a2a200e0cf85128b6f3f8c3fc878d00c6013c0258067088a126c239866b0b6e150440188368b6f49842db8643003a019c830932906fa08f4a584803aaca2142209c131025e19ca052c3cf0826029420447c989ae147628e88ba8d97013c02581870d3f359c2018d6a8a4f018c030819e8a2b012402585148a3b018c030819f1132012402584050a2614562718cd3030e35aa289c04f009213ee6f98c95080637b220ec4df1be5101602780491da108968539243243a42447f383b907760fe40b2850082bf000c112815e85a30b4431940938346024a159c14f05650ffe8be819e87f7053c16482fc8193032479843db87b6315c1d38c5087b70e941d88c5285f73f2c3e4429f86be4c2214cc66b09ae11b213cc2d722420b6a128d1e523a20fe4123851d26c506a63268655157d025631b8a8480df) (q (ReplayFast.packedGroup 6 0x38260dc047008634ca0bac0e9014203a41208231047a08dc24884ef09fa13e419d8175183e531c61386a90cc219945508ce1193201e409e8c7f1835326692890df1931309e60f94c70d6a192427784f9196a1ab45dc8ce300f205246138c1b89de13f427c867715420e7460d4ce389de13f427c849724a2422c9498aa11933309c60dcbdb177a37cc60d8c991bcd32d635a864909de13f48ee91a1154237fc65a814918fd32d665a845a983f13f4341852507820df424b8363027a2d743568cba983b01d4038849681d3124427e80e9079233aa074c4910d6a03a432485bb09de053c27e84f902f2050c7ac849707420f0494985250466309c5f18f49183637fc5358de5183e178c61f83e70086473c60e40e98bbe03a43308ce719c533aeaaa849699cf0f242b58ce580ee125a671c49101d213bc33084fd067605e40a18f59092e0f0492c8aa1186a37fa074c49109fa1a0c0744ce182924fe499040e9867603a40bc4cd1968234a2664d1c1229e125a662d3cf18f12f265e48b6a87530ea476d44eb89d6397265dd1a108b520c60d38830984f309c61a85e31a92060c6c04239817e3212115c2390455306e60d8df0971b178c6d447538ea60d541a98d0680d301a465f426784ce2e3211dc22d0476167a617cc2f1caa0d4c7164cb58d06045c86f866523dd32be8be880f13e9329e6d385e31b91327e2c690e8993b161ca974a3d8a9a151c51e4beda11a19da5edcbdb17d90eee1dd839c977304f45dc49d785ca275a64cc3e71bde4bb46be46778d06512c2c08f450a6919d62e083fc8c0b19d43028676811b02340574c97a6024bfc0b049939326262c25f898c990708fc99349c78b1a52424e2c5df138e15344e24ad595aa37521d4c3af07523aea2f4d4c50bd12b566418e58852f375471b83551cb10a4e14b8ce719d60a4c6764ad182f208dc0bd4acb95a22b545654c8d82522732645c047008a010464e4c8984120c12625c0211895318e98c86f318c520f627c883c990f504c611c35517592f8e5f18c2299070d447414c81830e32ea5dbc047176d2fb65f68cdb024a33aa63fce3d06aa398263dc5df0a12158c8884be381822f8a611cbe3018a02f46114c79804650ba639c3170c6530d66cc81831ae12f264088bc9186a178c6134c0ba5162a42035c3a500d507d660581f503fa384a625c02502c121de01880351a3503de07b8876986b2e8c6414c279b26060c6b54c1f9a5a178c69e4c1b9b5e178c6fe4bdf97be2ef2604c04318351d7e2f19453187d099e61a8e4f06a638a2070ccf917161d7c6ef80e104ce36c2070c6db0dee03846904bdf9bc23d245ef8c26971b36ac5c68dbc97bb010c60f4bd581822f525a2cbdd16892ef66258cf297172ef45ea4269971609a45ea4b8b97163022637c1831b1d31ae18b8a3502c131a616282fc97bb0d54a094bdb82522f6a5d6cbdd1a912e2e5c58de91a6a33cc5d68df49717178c5c54bbd818a2ef2264c74509912e2e5c583a51bdd319e9af802a98c714343194c4f83ea07f47024c4b99d2178c67d4bdf881a2e2c2f18bde987f36942f18dc4986b0d441aa8e30985f514c1a88e34985705640154c279bc21bdc69a4c1f808e01146a04c1b808a01046344c0b9c0e07dc73e475f8086302a14bc75f052a0a5c6ce4c13a82a4e1a56ccad918d62f743578ca2981f106420a887c981b13947244c0b8082319a07fc03101fd15a65a98568981333a46d08db303e22f7a5f6c12b025204846974bc997921abc5a247539a020d44681445b88b61d4a5f1cbe30176030c6174be3983a02fc6d54bcb979632240598c1c97c32f845f18be5817e02e46044be3984602cc6484be18176030c05a8c0e837706ec1594bdf9b5636cc69683b30ded2f760c38ca6974333e45d08c6497b704bc0918cde968b20445a24bd5a31246146524bcd979a53847234bcd89ca13847214b939726318a5e5c0bb016a30325e4c45b16892efe0cd819d00f9208e411885d1e3a2472486c5a50c6e24322c5c58b0b360ff25cec12917392ef605b8c90977715ac7e4807c876f013c1db807c97731a0c08b86a923dd2ede0208c70975f02dc05e8c08975b0ea437b4871808621c25d1c1871ae12e860c38ce4973f061c60b4b9d825a048469b4b9b824604c46714b93830e33825c7c1871ac52e361a78dc8971733ec37b8d3c97131abc35e4b8785a604525c1cdc31b622dd61a78dce85a33d640a782d096df01140208c8696db2db45b781fb03da386a5b7cb6d1c2a07c47164b6d83de07f40fc8e16962b17f48a74afd80fe2c52176c65715f90afe17682bf024e19ca278c637065a0bbc27892f08ea734946ba818718f5116e3a98185030631ba168c45b05a120465b58811030631d25b5cd7b10223252000c3ab00012d9e0a98fa91e3e436c7784b65829e1424334920a96bb141c2dd859e8cfb19f420c83d10bd21f047c9957505fd12261da81fd0cda12225abc1fd006204ac8e24b53825a04c40998cea969f47bc91c448788aa037c24347439f9a054c3a143ef84ee0c9c31f83ee968f053c86144579fd60d64091813108ad20460c28810968b31e46b981871a452d0e7068e5d052e345a5a0c1071af2060c0c38c7e85af012c02682d6967f3c2423a4b3d88b60b7259dcd2b030e320259ac3d12acd1a2e2ba86070d161282599c64d2b45) (ReplayFast.packedGroup 6 0x31ee26c834b177131c61a892cd0ce531ae1a58e8898cf3a646e684e51d25313e6278dfa98bf01e4aa24c31986213842718e9098b3087c0154c4f9db2139476f4c4d9c4e0d3c6d4441d989a10746fb4c4d89c2138c76a4c459f2a3bf261fc3cd095130d63c484a89863372c26f8dc8984f373c2708e9a97db17bc5f64b6389c63ad258dcb6316f6061458d41bb850606ea611ceef22b1307e333908495e7016c1f883e715e5290654284bd145d263e4c78a40983b016c1b780a113d9306e32682772ac63bca609cd6f2936365a5f6c5f70b3d2f966258c7901da319a5efc3c9078a180a5eecdd91abe060c6c643a9818202ec618406b80d60ea23edc3c10fb52f5602d83af07462fba5e5c2eb05de25da5e4c63b13612ee60cc8dda8fcf09b4137807c8d2b16b4261840f0fcd1a2e34a868b0d250ff631f89a687af0f5c1fe4a7394e6363a1ebc3d728ad2ede6fd8d6f030e335a5b5cb6b191e34cc0c48d7696d72dac63e81871a4d2dae0c2818318e12cee4088b3b16d52ebe0fb81fd16da0adc7014ad7aa4e2b5a12bc26504ad2eb656e82da813b2bac8054001817e0002008c09d002103c631880f0818f0e940634ae386762b8a5d1ccb91b9d2e6605f8b98973708041384569825215a2408c14d10210a7e1d1829e972b0ca49ed4b8d83f2313a5c5c12917352dd60618be49613142458448af82723f4a404c809115d000e0248002911f0c5c44747b78cce1eda403c64f100d09462dd8250818f02fc06342f58c7e0bd256fc66715bd2b162e08ac4936b16744da4b3f967e0c2a020c0470082332a0ecc1d911752d766b38d710a56350a3cec79d0a2d2ce659c8ed918be0fa47644a3d96ea370a500ca3d14012d1609781231aa92d06a2883ed07e2398a59ccb39189a0f9c62c4b3987da0fc47614b15987e36f256cce951cea0d446f94ad5817202cc62c4a45818602d46694a01948a29024d1ca01064e268a117c22f1bfd23de74683e9188920f61328831975a36c2278c4f117951f6e1e283f88f9b36cc6a5818719511d1648a82b48deb1d1437a475f8682060237cc4ad27d119d69e2844e8a670d94227451fa60e116a278c0c1175d0fde2e0824886ff02840bc43698b0e55a2162cbd5171509a611a947284cf054c847424799a22d041bf8d7880d301a471d4231862a0d12117cba319b103de2c4859707ed03a66538dd0804f03a4050802681c318bc31680f680bb24541584027804e050c24b908d07820f240748169092213bc27e85df107a08c402e822f1542147c8d08dff01c245ec61a40e182d2124427784fd01c108be0b484ef09fa16ec87f85251eb208d48d08bc8810b0ca44c0402789221ad427784fd0bbe20f41188fb701d2017423c80270a820f2498b8ce722521f1c33085db23ba05ec042814d055a177c7b8826723761f6c7b985a5045e13c44918fd1130108be4a98a0f0f9a26ba013c4910d6a13bc27e85df107a08c47db80e900ba1a0c1178649048e1ab43548027029233847b3917b058a494424b94d1058e0a445ee82b507423dc49e1823f02f62b0ca6a800b172a2ce463d812901fd009e12386a909221ad4117864909de13f47db805d0d0609a428485812616008c013802906d218cc635817a84d31244074824723421ad41178649298e13f42ef883d046201745508f711756099c6178bb9230a2f7a123c22f04d2091a1ddca0f135e4e544f14269892213bc35a8649046201743418ce11ece19942b2827f0b220ad4319883101e1091e24884ef23ba2a8427e85df107a08c4074805d1ee22b5463f875f1b6508be11880e90d0643fc7b3822f048e1ab433a91a104d1091e07491a1048d08be2dd858117da4c4c117852484d309a424884fd00ba05ec277853284d30eec07485070d061ab42ef883d092213f427782311f6e070464181e3158641349fa8b6d190e09a2123c23121fe3d9c2dd849109de13f42ef883d01d201748ee8247077616547b8824510622db40bd9145182609a2042c0850d06146c64181c1236e222c63586328ceb08d4116947304822d72299c5bb28e60914a2482211989091e34186b10c32091c92c40e1a60e038228fd3071975091ea638241234503a62ef805d092213f490480e90286125c1e4908d048e039c08290ff154237fc28f8cc9185d147e0a180e7020a33242db424789fa05f2074c05d092213f40c040e198262daa02ec5df00ba1424673805d241214242838aa1180d0176070816b02da12447db80e1183a13bc27e84f90bbe03a42e091e507f20f0424b88f7027a33241fc867507ae0e042e093f323ca1a0c2ef824700ba147c0e08879236e1aa405594130a660d5456c45339bfe2e346f940e9846230742ef80e907922eec58a849101c213bc2ef80e919ce4774118912907920c542998c1d177604f408f85bb0bb64c5c27e84f90d063314054930b2826308c5f18ddf183636c46fd8c251be607e437c4533998a0df2074c5df19921244118833b1ece038460e84ef09fa13e45f180e9228a2f7c8a2905d190d010e0218bb684830f04a01423180f633920bac283056503a624880e109de0f04852837d280612cc19a8c7881c303a4050849102ea0f2424b84ef01d208c4120813d262e08dc27e80e123422d12070c3c9092e04f40a185df0d06339c2ed859f2806047c33084ef09fa13e48d085670a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c28492b7176a0d545e1929b0c8a2e440a88ba48a5b2bac311862d08e6136a001c05b17d60d7c5f98bf9075a106c2ef84dd0b22162459b8b810c0614b4568800301022c5c57e8af697032fe402d8b3717d6011c5f98b7702620eb401a85070a124adc5da852d17de000c0408ba7162e463c6c08b811dfd2fbe59b8b77092605ec5b08d81191a07cc5c8452d97f2016c1d68b4b08c2037c809441b883613cc28485070ac62e5c603441b97d21424283856300b60dbc07b841b070e2e5c5bf8bf707ce28c45148a2b145a28bc31b85a90c9e170c29687a90f561b343e1869106a6272a20dc05b17d21424283856309ba2e5c5bf8bff17ee2fbc20d813107ce0d7c22892548837016c1b792a501ee14245bf8bf717de124c1f3835f1456288c1b9838d0dbe1db420d40898306061c5b08089162d2fa628485070ac62e5c6014bc78422461a5d3c5990b1209225cbc5070a122a8428385091d71014602d803506de3d5c022805125922e9a049cbc3174a2e4459b809316c118a65e88bc3069e2ed2129c05b0c5e141c11a816f0f8a2e441298b3687570eac0fe81f1172d0eae5e381ef174d0e8e02d83a307562f9a30ec05b06de188c31686290a0e187419d8c62965706645474129825204bc5954ba983de07b45d44b6989262dcc0628b68800b016c023800517d62f9c9ac8be89b030cec9404d7d80b60eac1d68bf09af74ad49634b8183e607b45c0443980ce018421c484d909a2a426bcc491015135de54882eb13b535ce62f858e83c3019c03287c682eb41540ba81e09ae319947a74d698bb216cc856808c9a37346c5084d37825e34da6b1c6851e75327e64e8243193e3dcc0e4408d811a167a69bc125026634da380c7011b69330e6618b8f1bb9357e6e38d570306361a6a0d4e9120534f62ec84d69a5f19ac16e4d079e820e625d6c64d242619ca390c66b17591c46388872099b713848714bcb88e22c5431888ce977b3cfc1a342798cd609e24f5c9eb1d352e2e5c58cda916f11bc02788b6962b186430f8470926734bc69e89ae923f247c177893293af22d445c8d40934326845e589d681d303a458a82951779336e5ce8d07024e336a5a9cb531abe3b5c1d78ec096032c044664cf581be216a20dc41b16a70ec46b145698ad22d4c67a4cf19d0a39343368e8a8ea700c401a875319e133d66df812b025e33d26b1c3ab07663b1a6afc3ad076a3b126acc235173606ba6a5c37b0801352632c90071e4934d685b8d349a87087c44a49658a8e15344b24d4187623d5a69ec2eb12f134d611085bf193a327c2cf4d339d3611546ac49a19796268201bc5c1006d34be17282ef13c534b617e8e7a98470bbc3268c229a5319341778277243647222f4c06500c60c1416b44e9883217a427449eb9d2a13946e748c7918e447a3cec5a30f3921ce32082ef0d8d1cd617082db252621ca297c54705d614bc3048734937b27ac4bd82eb137927ae17789ea85d30ba47fc4435886a3e9a0e9ca8503a627624f5c9bd05ca27aa693d07d28d52ab635c8aac959f2e6c107944a856709fc1594acb95962b3a691c13b23e1348631b8a0e88a718dc2294d1b955e074c4f2445384f6114c36e4d159e3e184c2c1465f8c7a2822229c65f2b12114c39887b49a230d9c4324d0d85ca4e12187c2770c7619fc1874cbb8a8e24325c6c33721892c9e5938e52970732ec5c148f791ee3a5a524cb8d149238240f98e2c8b2b16546ed4cbb9976394c1aa8e329a170b5c5d64d0797162e7467a4baf829e323ca9d4a4983f62eba37cc0f50df111ee52a847b1491341666584c31a0729e423d8aae9997332c5114d01941e11ec5014cc99992375267eccbf1abe06246c64cfba93e375a679c81d18f2017265ecd8b1aba062465e4561841a090c15483048abf15842af807c996b32d46eb4ced877e500a675c58d0b26180a06bc0d71e61339e6608d8f03123582670cce111b5319e6338e4a99cb188416e4cdf824e04b40998cde99c709fc1584ce18986221266bc3a7076a3a9a668ce5b1bae0d5471c4cbb86a60d447154c6f8c02453a2caccbb18de34922c7c58f0b2a180a149c2350525332e23d8a2e989b31346e34cc99b12060c6ad4cbb8306358265cc1b9035d32d66c5818519792e7e6128b9f182132a66608d61030e376a1c2c54d10090e0e1c2838300f64b820c5d33d0315329e3c08a8499334984863803898cf39242708db0979b2f348bc8dab09be36b25dccc671772137c2708dd4991f053c9054c8792a611ec4a34c7b877e0ee41b6453194ae14c44aa4c6797723aa42718dd68a6329e44f285311549036e04f80da989f18e43634c3f8c761b1a5dcceaf1d5613946ec4a3d8c6e44b2363c64d242619c21fdc6390ce10a8e60e900a815302a430e858901fb1a6435e40a98d7a02a415180fd24c2378c8638221029a1b045488a9527ce29f453789a7151610f436382ef0faa1a8483987f7151a3e4c61f8b0881fb43148638635152a4f9c53e8a0714de269c21e80fc854723fc35e80a9218e2a4454a864d140e269c4a58327105902a636086bd18f6319c2d894fd168e1a0430f861909aa066420e8df70bde18042fd8db11bfe2ee451e81fb076a0fec8be8d3b01522cec64a8155016e0a8c37b8cf8883b10746274c6791fe31ea618cc3118cd309e6138e9c98fb376c75884e11d69) (ReplayFast.packedGroup 6 0x5cc2848507256e18a49378f310005002e5ac909f1236082c04940079806016c1b789ed01ee0f8c5fc80030b2e1624284850b166e2fa40968d0717d61804003805901064c6a002c00b00a2017c0028003013a054202fc5410006066c31785070a1205bc0b98b9725a208d43e28fbd165a26ac4d48545135d0146005800515d6000c02d805f02522bec1f890b700a20202094c00b00b6017c001919b02de02041f38bf709ea301a02fc00b000a2bac00185070a12158c35c805f02520734028c17102c62bb402841cd8016142428385630d72017c04081298006027627f8af281030014311862d0c5e141c2848a2b145228bc518864f0c724d5c4c487c910c20b8c4fb857b0ce1017e005800500062bac28485070ac61ae402d85990b1205940b98aed00a20f9c02f865b213e082c122405f800613dc5fa405193ee28c4512832902a62d6a01ac00302e6094c5e8400b800613dc60040058006016c1b784ff01ed000e2848003000a013402781e100162ddc5e988fd216e242c2618c1d1111002e00292c1000a0784025804900a1001660e800b00060014283850900be2132002c00b000a000c97e90ef25ea2dfc01a878717ed00d602d83e709c6289a005cb7709260014001805b06de141c284849125fa43bc22892f518062134005807d15ce0f145f58bf31802011c1af91711696048c01a80f7010100d6023805b18060ebc01a840f07d207ac57b87590d9207ec0fb8bb5046a2e42040c05b18060ebc5bb84930b2216240068603013a08d40408af72536457c1d58c84813b016c1d7803506de44145c8837503ee41fa040c61d275d002e02d92f518060ebc01a85090a1a047c0a18149027a2cdc5e18b4b01be07f442d82b9057607945d24005a16e002c00185090a0e0014426808115d6101c2a28ffd15390206557947f15d62a12005c00b07c6000c2848507000a213493a8b7717f2124c098899517d6001e02d8b97000e18040fd8bb48017000c2848507000a2134005805f82a212f402f8aeb14fe1514540405f95d62902005c00502a242dc02d80030a12141c002884d24ea2ddc5fc899517d60d7c023813109260ebc01a8b970c022ed40fd805f0ea21d5c1bb800b08a245242a283908017001402d80030a12141c426927516ee2fe44ca8beb06be0ebc0238493026200d45cb8601176a07ec02f875706ee1444681929f1fea2bac6534005800a000c6018aeb216e0a8a002c05b06de00140da80f6800b06d40018005216e0272002c00324ea289c28485070a162ddc5fc8bf3092604c485b8005263a0ef47da8451158e0aac5d28ba913ad001602d800316ee0fa457b86230c5a0014537847301022d840c291a1162d00160018a911526016c2838a8b07d22bdc31c846101023f147fa8a7c8007188c3168003000a0224276800a81130784027804b091622ac960880c800b000c26e86230c5a0014277800b91463eda002c05b06de03dc0f0804f17aa012c005804d006a122c4558461000a2bcc1f389f317e22f9c4388b48800b013c02581e1091622ac0a8880c800742dc00284f9000500362848507140228fc2a18a42800b0224002805b001a0f9c5fa400d801a022402d836f01ee0544603408989de000a006c00309de2dec886800307921f1c102820b03d201dc284850717b213bc155800512e60e8c3168623092e11dc5d585990b124b645b4805b006a04a443d805f0db632343ab800d13820dcc0408af2800b000c2778c008007106c001800509e606d42138995269a0224603929f260e2d32044c05b180e4a7c0a88b4d07e202240408af8811305e48d08b1a800b000c20d86b7039a016c1b780f70a02001447c8079077a093c36f838700b60dbc07b808902a22bcc1f3816916be19140c18b488113016c1b780f70a1202245fb424f8b12164428088f9077a180c03a805b06de03dc14f852d049e1b7e5bf8b7307ce0542296c5090a161c3a14fd05d15a1093e02d836f01ee01440a883e7230505462838509251901465a8818716390016280805b06de03dc001841b0d6e177c26e85910a0e162412780050c060f2c0a8805116fe2dcc90283e71451054695681031fe50146249805b06de137420d85df0d6e000c280824f000a0f2c2c485910c0635f4311862d0a5a04dc7ac8ff310c2457c80d930708a20d2c0ca805117ad00166be805b0a0e142495b8b69053e2da42a08d7d039a1b7c098852d260e114400281508dbf2ecc1a98355179e2f1c5e0424f80b60dbc12785890b22106c301800301ee2bac28086b7039a14b4568814d15de03b4040951f15e60c945188f0513ed093e6be80030836177c26e805b0a0e142495b8b69049e0a7e5b88b73053e0f9c36f876d0841093e2848507256e2da42a080031af6016c1b780f7083614046be86b7039a137457e8451000a05445f88bb307ce0d4c5188a29049e28aa0a8c05b006a12147ab87790eb205441af935907222ec40f6876a95fb2bac26d415180b60dbc07b850917ce02263de83e71455000e00184f31801000e5bb841b0b221624280800311f201d403c83bd0c0605440448b4b0c8b039499b415196ee2b4482e8b17030e2d2c0769336800714045bb8bf90262016c1d6849308361adc01a836f0b2216245f580030a5a04dc7bb8f5905720a440a88c030c060f2c7f9915f172256645d241518926)) (q (ReplayFast.packedGroup 6 0x402c54786d38bb22b122e9ca93152218dc2c18a070a322a541a189db12961fb43f587f10f221e343a690f110aa1504192832d134e053c1408b07151621349ef944b151e41543c28f43163d0ff612683fc8a331ce4549894b0ba61a6c2c18a07049a3be40a6815d14fa1a8c36987fb0fee402c3d286cd0a322a2c58383fd934e0ff48de45198b06281c11083350f4606c4050824d117618f481d8519065a0dbc4d3836915891ce634d8583140e22ec5708a7d10e21fe43fb878d1f261ce451383d11df20534254860d1522431c4d393f12b46160c50386c111761504426822116122b8419c90c51bc6186468893388e73160c50382210672252c2e9869b26da515493187830f461b0430c89a7151617c42fe82b7152221cc29c884c8d8b10243b48f968b0722244d394bb1112269c0a7824d111a1a2443d8a950d06224c44783290d222a4436287e50cca3c7c451894b042e3f443098739029a29f44108573118e2e249218a270b062932463c14d1aae357c6b88189019232da451c88d065221ec54a8893049a1a443f28f1f1112269c362827f0cca053c2858a7d225e252a449c6371521223e444833b134d1b16548824d25e21fc43a687e51e3e1fac39986c490f72234548824d06524bc443d87e4911b2a4c444843f134d222613b8291049a0c9c4468a9307fa47d48928405211e1fac3a4872b1112177c54882ef20560d5c1ac829d03e6030413591b123512236446832704ee2a5443887f71e0e447c4a5488d8d6622265478a912986252a43dceed10e33e9c526446d9e3e054c2368b668e730ca439c824d0d21218605a80c30811212e4fc888d15c228da0fbc1f710964fc4517893b27c628a242fd3f11451212e0fb8a23145a16c432b8b470d72289c35087f90f1a20be4c48ef5145d10fe2d882de83ef27dc86389891446195c193827724361d1c9c1878d0e56220c51780890c760bbcad18129205611fc23e861706ae0a7406081f7087e1b6a0d1ceeb090d042e32c863f04ea0cb4172882f109640ec348856f0d3a35243fc87ff02161cac399874d232e0a747c88f1903e6068c0db91a52719212e3f28eed0f4120be172832d0c7e4bbc1ab856f24521d2236fc11d01de1b7a2eac32b13be10143f287f71e150e9678386cd1615097619482171eda3c7c3a387f30fe21cf43c6873304f6215431b86dd165e0bac878805904c6098466d8358811b42b404641ed87a61754053912f042e054c44985850e7e1d043f480c10e3a1da4382844304ba5524872819103da0e94091885a848f05f40bd91a11eee091a250c4bf0652405c2504825a18e34b240cc43d16cd18ce1418632901f415458f480d8be20eb23e4cc33185a0d5461047c78c761de61778bac8a871de42a1896b0a9a25b23bcc96912ca259a3b5c22318b11d6622a8e6e8eaf165484381b48ea3188416c4085865a0212390ca89150228944d285cb0caa16b442f470f829e4f1a36fcf7724620ac2364c5b5075d19f619689748cb74194413815314051916196898a8c6706fc157462f86622072316d23514410a2ea7d815307a2183430d40e5805622dc072828a8c53194c89e41d383a62812312c9f7145e34244e846239b2234ac22a8d948c3b34cc74743a384260eb21ccc445085619ac9158471073204441d140018002358a2f5c0011ad10236000808c8b8700045de459f8002348a2ccc0012619165e0008bae8477000411d459180022fb22c4c001191d15ee0008be48ae70004987422b800208aa2aec001195d152e0008c8285a30004168452d80022d3a288c00110950fce00083f28a1b0004572450b800217aa284c00129a911ae000846a8a0f0004a9a44ed80024d7a249c0011e71122e0009350890f000440c4467800246da230c0012609106e0008466880f00048f743f58002203a1f4c00122c50ef6000888e875f000479f43ad8002167a1d5c0010c650e8e2ae89c8872309fc6974377996a1e9c67d43758bc60d721b9cf2714250d7e31b8ab085e3047408d801f00e202aa15fc0010d061aa46394023804600a41ee8572854703b47a8922b022d0a7e8ab9143145d094e32782f10a9619c2127d14b12e10816693864f03d7170ca9c41e5a82608bc33681e1a19e37da0ebc59307be246429c41cd8c9a19c20daca731bb5054616b872082530c9c69440f780e62b3a078c5d3118d038625f8c44813b18c456b40938d6a2ab2044c3271835020e2e48f6481031894078405f8c6e2f2202dc3f519d9016632982be806b169c33e400d805e279a005c0b9105d001e1d38870800b064c6174003874e121a000c00100ce018c001849b0009000e00184fd000b0224000d0b700022bac00282a28003001400080070006051c2c8858909363f4c5ef4007a006300c0eb8003028e016c1b7850709360f1407b8bf3001a4a4420c840f14c50006001805b06de000407b89ed02de0594005800680030014001800102e205bc4129373253618a2000c0050002300c02d8bf9075a2cdc5f48151006a2bdc1f48bf30c022ed44f780bd0dee2d2c0018139000a47f201acbe91806001400185910b12059401a860301360384028c13923f9000600185990a0e1624284800102e205bc95b8248800315045fc805b0a0e16242848b37025a014457b81b5256e2fcc5da83e9000228a454b81f305be405451840518006) (ReplayFast.packedGroup 6 0x19435b80671776013401f80df02e205cc6668e1f1d9a07c40708ecf024e061c0c485131b220594768802f18a90386024804f00aa147444c806300c2019435b8067177605c40b98ccd09fa1b2c6f640df809e01340258b5c80ab037c44c805511b6048c0bb88df01c214620bbc123113205dc18088e282ef0dd4091c0df00aa236c44c83d3009e0134024804b092e22ac1fe847909fa237c40088d30c6e19347f181770a261fe43fb8a450246060c3c68f930ce619bc254854108864dac461838902e607bc70f449780aa22640278049009605dc46f83d3009e01240259053087a1fdc7c984a91022062427e934280ab2264027801d0092019c46f88b31da242fc1be888500aa0f3c1f386c510250dd6031806709360ff20b9c04d009214ac65084031c4505c602780491da633642018edc81bf147403180670d721ad406f8497204a42ea06fc4dd0a02064c027804b08de012406f88e711da226c474864d229605dc3fc87ff0f1a1d340b88f7b19a623940c4926102ce364a0b8c4111446515441c82ef06ea568a06fc8cb0326037c45488a502e20c9419f95a705de20ca0b8c04f0096498430e80971139037e030804f0092012c03280671da23b3c0bb84551d9a104406f92610ada3b4c2f182711c7d037e0278ecd00923334093817302e21a3c62a80df0d3d25ae031804d0096019486390c5060a54ca4b4c04f009a175c9ba4967809e01240258b6a92cb0124025845b17122cea4a5c5c72ae512861e986090c2a128248dc17d2aa2060248cc64d2442497247ed4d705a614f41e4912926de082c7c448f985f6255a463c557289522f617582e5135d0f161e292f2917750ec86548b98e3a095245ac329203a0d5c30488bd0e9103de07b82709147053c48a83aa912717041d682231a85057e9c9877102bd223e0278023073d22364d886b715562abc1778a1127122552204c0852af61022444c5d9092510260428a1085f7029cad582fb08111e663cc8f1a885300dc214821f158510262e383cf08221022214c0a1217e10a43c19115248d1b162e880a70d8921ee82c8faf0fc9147e28f817a8be717cc64e45af9eee05fa274c5a709d100de85f93cd077e02848e392650b5e00da274c5c904ca13a2438c4bf02a621c2439c3d310a921c6795846d0fca44c242dc06f0d212156194815308da1f9489887bb0e82181c61a484d87b2529485342d59bca331c0c38d6485a30b54168930683fb37546408d5a83f307e40fe85e68eb305ec0bf80cf033d1ce66d48ca3030a35fa2c1cd831a9e06246564407a19a4574331840688c7160c23190de8dc703b486641ef83de0aec42d46db82625582059d33708d24cca017c0b3005e408c997469fa35a4cba244ca7f09822a7211cccb31cea100c73741ab8eb239e20bbc69f18e9031e73a8c3d1966031c737412d89ca39e206cc33502ee08843d181c10b823eac03f80d90356028409641ab9f56028419a81810c023f72096c18107ae01e47e940d9866a3eac11087a3038202841bd810525c601e41fc860124c901fe0bb8221066a0dec7d587a30382028403f9411020a4b8c1fc8427229d02ee05d80b3192901fe19a82210f4605dc0d580d923d600847d58fc1034e06840148207014206740cd8163177e291c1fc91ab076e14ec03f86b704e101fe0ce819b066a08843d18fab040e02841fc83b70fb60e8426e83e306f621c42ef9293295213dc15c807f0d1d02fe099848880ff02fc228823900fe02cc05c8c5b188230dc6288c290a560a544d5407f80fe04b4210876f0db630e462e8b5718a51b6e3be86da825b00c462d8c5718a230a409692e680ff01fc99591470dc61df436d8e711d962d5c76b46db825a121211ccc8b19aa32cc6088cd919a604b40fe8238817f322c08b873910aa048406f884d0db62b5405f8c1090e3067419a82210f4644547d548559c3e388c712800b194102fe05f8cd2909b07bc0f88e7e81b3164c06c90a2901f176413840d99f560cd411087a3040e03642f9827082ef05dc1bdc28f02aa41c20bbc0a1066a08848cc89b51ee61e8c7d582070b820dec77d9071050e21bc0bb437b81420cd41109199136a3dcc3d18fab040e17040aa815902ee00ac2f98d4a82ef26d48a78271020a0354068817706f630aa1b9c37315111ef64d2810b13b11ce663a8c171ace031c6b5468f9a3a305468f80c718c918a62c4827f1679174e08686288b07101c7b444a382a60f4c251452f899e0e5a100c201101d14866d18c9b030e34fa12ec45304b90bce20982f306b10e261c485490f790f1685c95a2854f0f1415343fd80963b8213ac4070239098e2ec923c849b160c50382612692098428c8a950b06281c54890c7134e18eca6989db0ca635dc2df894b049a1aa43598a8f0b920994297921925322a342a08a8b0c86498c29042619522160c50382612156269c1778a93065a146454a833529a20bf472642619526146454a894b0b06281c45d88b511720d0c4ed85d304be09941318261151e224c34789a704ea0b941fe8b0f0fd6194c399878d1de644fc02c90e30ce11a3e2da814f065e4efc85483bc87fb2a4c28c8a950b06281c45d83fd065e2c1c54590af11fe402c0508fab158a47442ec91c28ba7146454a8583140e0d0c4ed8a931296093445d8a910c6e174c1fe868f065e2c1c54588ff27c2))) (q (q (ReplayFast.packedGroup 6 0x1ae4032806301be0c1406684ff00960124a0980170d421fdc7838837029a0bbc8a888f302ba21d206fc01500c2019ca2a8432819b127401f86b9002a13fc031806100ca019c0668339192d03360318067002a0184219945500320414a08403f809a00cc00a80df007e0384475403f802a00fc06684271156005c00a840d07fa11e446988991196193431b85d10b4a29ac638860a807f005401f80e189f20ff201fc14d002e23840ae803e81bf037c0ae814d1132005c82987fb0f22038400a840d0aea0f4c1e78887084e23c4a60881481c3005c82987f71f260054206923f0d8a205206fc04d002a012402580e1195247fc06f40e1802e1a6c1a540df809e012c7528d6108aa3ac201fc86b29de23aa019c033002a018c0309323002e1a6c024804b007e05741a594e4807f00cc01f804d89e6005201fd139002d00ce024804b176e00be00a806300c20e2a00bc8df002a00bc01984ff09e6005c03080490096019413888cb107a204a019c033002f1adc0318061033e1acc00c801701be1adc032806301c20c1400a8061009a012c033843107b200fc33282dd05ae18c435784b2807f018c03086b7033e0194182803f10a1038600a86010d6e1acc2f7868300c60184026804b033e038433283f504fe0b744b2833b00c601840328067192e16dc25882b50a960602070c06300c21adc0cf80150c0217ec87f833b0d6617bc341801d00ca019c18180e10b3a259464b85270a96350421840e180c21adc00a860100ce1e0c21840df82c22592017c02f00660054300806100ce3eac218403f8092012c01f402f8096012400a84ff09e6019435b8fc900ce15ac0178063060613e40f288d2819b13044424055809e01342ab855a806700540308067086d00be332834300a9005600a80330d1200bc35e4055850e40fa017c033002a00bc02a806300c2067c26880490d4e1abc341804b00ce033424c82d708b605745dc8a9111c621b4229885280ab00bc01980150d5e0152066c06300ca0c0c18280cd0b1101560318061033e006400b80490096116c0b08221002e00640318061033e0124025845b02c2019488b83050bd2037c02a8c0b2971037e0328063060a012402589bd297101560318061033e012402584bf29c900fe45e94b88067005401780330d7a240403180610d5e067c0cc804f0092374c4534033802a00cc35981a480670054017803f00aa232c357824d181e00ca02ac0150d8100fe2de937d00ce02841eb403380c60184024804b033e07f200ac033007e005455486b9122d00560198127007e00cc017805502463e7c3fc878d0caa13dc031804f0092019406f88a710920c1417795a301c20054027804d0092012c29081870a5632c206fc6b910860bbc839937d120900fe019802f00aa048c7cf87f90f1a1fec3d6865509de00fc2a3812702e2037c42295a31065037e027804b2b46037c41c41718a8e3e7c3fc878d0ff61eb4026804b114e2124aac863b2aca23ac431885d05c634bc335863108bd049e86388da807f229448b803f26fa241a01fc04f00964b1406f88e88067226402a802f02461a6c0b8849d0066114426d403391a600bc02a812302e20f4c31b8055024601340258033106e00fc17182eb11560e44428403f9f3e1fe43c685cb20e61b1c2a090ff117d00ce031806505220c1431b802f00aa048c7cf87f90f1a1cac3fd87690b96195427b84dd009e00fc0248253065a0bbcad180e11de600542a4812710c23d5c37b8033054105c627b817102e6132c455417382e63e7c34d8019002e0124025817702c20d2c22d4177866a05dc5838281100e23ba0bbc0630092012c032830510760cb4177870082e723cc26588e882e30e344598967029a0574a778868824700bc02a812302e2237c29486b5099a133c48b89130a8e0e3a0b8c055005e048c27b84ef02e21abc26684cf11a6019429480670ad6232c2a38173009e01240258eb31bba2e3c63b8455199d05ce024804b11c2226c1e9885503fa21ac2088221066a288c5c2878282e31a2435d81238d6e237a02ac05502461adc46f86b9009e013444f89690ab6150445288a7109e18dc3d0916b21e1048e02a889f1f9222a409188a50032005c00d801d11421934027804d24ba1fe43c68171114e16f4a2a88332b4615042a6945b0a7a2274427861924c20c949ff4171a4ba1fec3c888a710fa169c0b8854d26fa22720b8d4051015048e7e4879a80ab0154461802f09ee13bc027804d1f92048c0b9854102e21ae44b485d70aae14fc31381770c96237c31b85d11fc61b1c3fc87f705de0bac3668857105240ec2d48325165105de48e885d121217441758c4e82e300bc27b806509de3f2435d812302e205ce7e4806300c2013c026804900ca516c29e853b0ab60c0c13886190b0e1aec34c8339068e0a5c6688dd318fe19b472b84031959048e027804d0246245c35c81730a7a186485d417380ca05c6033937d0ad9048e7e486890d7625a42eb885905ce04344744055809e013402a86b7118625a42ad85d70a8214fc32588df0ba21a743fc878d11a6214417590f10c123522070c063009e0124025806505220bbc1828d531aa2100c63640df8a2a42ea02ac055009e013403280670d76230c85d937d0c3215b429e40559f92230a017c0551f92230c024804f00aa147444c806300c2) (ReplayFast.packedGroup 6 0x2a02078c171140a09340788a8305ca2522078c35b0fca3c7c3f687690e3a1fac54280f514da05c45028329115a22c40788a7f0b52252412e88c1223e4bcc4ec8a8904e6183c4d2866b0bb22ca42a08545150214e429b81cb070e09f452540f186b605c450283290d1203c454489490fca3c7c3f687ad02e2281497989a5038e43fc29387d10bfe1eca1adc095150a05c450283290d1240ec24c8a7f014205dc4a4940d13490b962d28329160a09940e987490f820d6c27194c083a70ca41d2417182e2074c35c824d150a08044a486b309062a220e9c17103a62a2417283018d6a0932172ca8302e225241328a850402269417785c903320d743a587912ae2147451241d3950a1a6c10089a502e20bbc0e9420182e2053c5c64171866a2a1c172814f21564efc0ac820113b25344544817107d203349e181bf03b60b1c58f420185ca4efc0ac8b0714fe0a040a78221150e0cd44a482b929522a1407a93e114da2a0c28880cd0b6a4f0c0df82450f0a0802172c9a50602276406c8a87066a25241968d0d0f7a0b945418a890d6e402ca7f4301950e0cd4a688a89065a068c07842bf8bb21b220e9ca89150a2a0c9f8800914fd03d607a8a89057e074ca5087bc857f2a24228817081eb156c07a82bf06762694180947114090c0620287d71dea1adc12642bf88a203d42ad86b70f021244a688a0506523a6c07a86af092e11440b88a890bb2159435b84d281eb156c2ec845113b20bac2298a0506021b24512852b0abe26940a793bf057e03d41b5455f865a44fc81b8ef68a57276408684510d061adc3c084910a563ac472d8d5d029e1a9c2cf455b9506156c24bc451092e05c45444497929218dc5419497140a25245418a4b014e088414383430cca099424b83230f761f843f681cb1171156e32889d912920bac2d286370b9209949f08d0d243229fca2689a4840b169431b9559071a1ea43d582050d9a1f0c3dd834f139514ee19695111de914ae3c082fd1cb5149e87f88bb129215042ab83f5150240f44ec452184ee0c9c4b1877a89070364512864d22b2120c3fd451d950a515406c8a05134a530c4a4451385ea281433f8a4b0142431c19d8177150e29fc28985030b5214745418f85277a25241e6879f042e43ea28ed0c705ea28145438949292e144e31e863f14fe05dc4d2450d882a292a24bc32506524dec502430193b20c0406c8b07005e29fc541894902be2a042ed804a86030bd454483010a1a0362180d45501b10bd6180807e83470cb431f8291150a19340d1939d1409068e03f8a25129216b4a82417194da3ecc3fb86cd092e05c4148863f065a10143488a050b5a01fc512417194da3ecc24b89a504fe0bd41928329140a2c1c1808a8514fe025c4038a83150216d42eb8669034605c217ac4970a2629fc17a8a851f3252b454144978d12125c502851d0a1a269228ec689065a03c217aca810caa172c34d851d134a18fc17a872100fe281228ecb07140a0ca428e45138a2640ea28ec177144a16b428ccabb129114365438b0714fe16a431e822101e20c9428687fb0fee1e9436690af2016028402587a320ae0da2078c0f10a271f94776850da2462522078ca87093240ec53f8177134a0364502827701e2252224cc50d150d125e54385d5134a12644ef84970fca29fc0bb850da016450c512449986522a1a24bc9df2445117e17595ac875301bc3dd40bd875236c405e8c2488b710ec7e14015802a228a22ac015112510a600a8428806f005401b407f802a01fa06cc01501b110e600a876a81cb00540724399802a0e62011c015004510de00a8d78884700545e54403802a157a1fec01519e502a600a80a887cb00542bd43c3802a1f9a04ec01501390ef600a93ea80bb005402e4391802a1d121c7c015177d023e00a808e805b0054016438b802a0f921c4c01515d10e0600a8ac286eb005446b4347802a143219cc01508450c0600a8ae285cf005457042d7802a2b72150c0150e9d0a5e00a8ada844f00541e141f1802a2b220f7c015148d079600a8a3483b300544f841a5802a27220bbc015130905ce00a891482e30054488412d802a23fa093c01511f5048e00a88dc81c300547dd40df802a233a066c015112901f600a83bc80cf00541134065802a222a031c0151101018600a87f480ab005443c402b802a00aa027c01500f901366068e40809700545624049825a39d201fcc7d049900be00a86d2803748b497840198d5e116a00bc5d90759005600b801509e6006c024804b005e2cea00bc0170036018c00a91fd00c600640268105068205ea019c277003b193424040179ef2005a00dc033007e006c00e804f009b013400a401d80ca0072027c04f10d10076019803f003a013e0ae81d8803b21a400dc03f029a005c00a806100ce007406680e122a21fcc3ff8f9f01be10dc34d804f003625a402a8823183e2e541f788e481c3053400b94ef1091037e00b890b0baa20fa066c01d00cb00fc01980170d360054031801b00ca019c85d83410b7e4df43108b3109361b04126830512d618042f780392376170c0b28cd109c23132026d45505be17dc21c401d803a005c0a694ee803b00fc01990c71202005c34d8015003a019c67081d9279a0e0487f85fb0d8100fe00b8015009e012c02684f908de00fc326865711d100fe00a804d007e)) (q (ReplayFast.packedGroup 6 0x3c435187f71f260a040a7866b07d2037c21d814d0345094e0988a33006627dc085938f0cb20a042d28331145e0e141294131821628bc12e86b5146209f44e8893b0b9204c213ec29b131228bc12e86b5146218dc085827f04fa24eca4b913b13ed0a6e517825d0d6a28c408582ef270a24ea13eca2f04ba1ad4518863702160d0c13e425d945e0a6c177825d13110a6e08585df0366009c517824d19960c34199829b13a10cce1758e792506396a186c1b3049a332c511810b004e0ccc4e889f524623cc40cc830c86670b8c14dc24d0332042c2ef86c30366288ca6989f704ba2624417832729b9097608585df297506ce0d9824d04ba1ad4518425d945e042c31b825d04fb27dca4b893a84bb042c51085c703660934267893b04ca04c44e8923d27da176c1928cbb145504c608582650c6e169417586531a1a4f8490c81311311094e5838a28836724ec0d980a7144106ce08582650332288426e85df082a10bc0d98dab22b632920d9d14f1fa63c0c648410b83660974129893b021626241268199145e472ca3889f68217094c12681b304ba19940858a2b145a053c1fa827f0d6628bc518863728ea22ec4fb8a2906520cfc2a2903b144641e47ad425d84a6093451681b30bb224ec0858a2b10fe220c4e886b3145e28c412e89f70d9219740e78a2104fa288c331819905362624a418487277e0b9622388648537409ca6d8f1884fb073c19e838d0f5e1ec47e586d104f9094e51686b70367042c515893b0b9e21fc4418a330caa0b9451880330d3a27dc3fc87f70ffe1ccc3c68f930e9a0a6c26e83331312287c196863f13a23e841438575145e1de4ad18c2305e6094c0cb854903663d5a199c10b127628cc1728a31006627dc51585cf0caa1a741408b07065e28a44038a2e853728ac2e7865514621a743fb86cd006627dc126829b131200cc4fb8281160e28a4acf94f101e10a6e518832d0c7e1a4c19a829a85cb28cc0858a2b145e00cc4fb8f9f0ff21e34172898905de41cc42f42e5946600cc4fb8a2d06661ae4a8042638c6e117a098c54121fe28a2085ca2d026224ec1318a33145e1934085898922b21fe43c695a30a8228bc32687b714410a6e096900a84c7042c4c486b3145e0bbc518832d04c628a481d87f10e9a1adc817824c84c728c419685b5145e1adc177863b0aae548c9898a210a4a06c40e0826301e2402c8ab87eb0fca1cac7d4829b0c2a3f0a131c32d145e0bbc35b824d0cce134417289f704c63e72085c989145e288c0858a330cc216d41d28a290c8e54f42ab862114621604989852503620bbc19686b7049a3bd43eb86cd0e52455c2e6900b29e227da1d2c10b146628bc51189890d661adc518853b0499042e4c481f71462288c1f789f70bae1b241e6810b050e3ecc3fb8f93036753c4838924101e1042e4c481f71462042c4e84131945a04c451881b30d6628ca0d9c131146216c40198b4713ed04c60d989f702620d6e0198a32826306cc4fb814f0262199c3238a290d121adc19f8631050a09fc14189d106b6402c268829686b71d8c517433f849a1a24288850b087603c48058153241e567a0d9c14f0262199c3238a290b5228bc31b86890502121c285843b01e206cc51986b7201618b20d9c667029e0a0428580f1090e10ec033864d20de053435087f71f26068e8f184a8826304c40d18a330066520c4fb41a3829e19843238a290b5204c435b824d199628bc24886850bae068c1fa8acd13ee0ca449d8fd1029a16d419d806109563a6a0d1ca2313a209d40868d5d0d5e35b2098ca21144603c43448a2f026228cc35b824d0922402c2698ccb1dbd04c61e9865129ee1fdc7c9923f029a054c9df89f6806704c451581b3127628c446085a50b5200ca098c131034628bc2a28547006728a40198a2c836728bc0d985790c9a24ec4169159233a26243fd8273029e07dc19f958701e228843bb85a10d3106ce19381b2834728bc326878d2b4626240d1803314520d6c51885a9118224ea1adca2f0f1a1934ad181b3a18e26220d1ca2f145a2af48638a30826328bc32687f90d3a174451040f58c721934193827705de04a4044882d2436148409887470faa06cc1ab95a301821544392403381ea18d40a78643131228c45178327006503d6183869b034628ac07a86468347068c0788f9f0fee3c1c366835b226a28c21adc7f71e0e10fc4c492f31275068e183869b06b61fdc1d281a314610e96183869b065212ec7cf8a2b01ea191c31a814f131228bc13b864d0c2d0d6e78386cd26fa28c48988405029a262445d943307ba12e20d1c1a31f3e28aa0d1d53d01eb19a431240f1812a093407a8a8701e20c940b88a050346269454282ef05cb06641ac84050e91068e19d80f0812b068c54180f5150e05c45028949012a525a0d1c1a30d6e2a220d1c0f503462a1a07ac34101e305c450280f1150e431c4d28a85064e09dc07a8a890c9a46744a440f581e22a1c54290c7134a0bbc0b88a05064e498453f86b50d66093454185a30a9a14340cc83590e961d243c88f070bca15f418440f181e203d454481a38346269417285ad0a26289207ac0f50d6e03c2172c171140a0ca428c40f582e228141948a8301ea2a247cc8a8481eb2a0c4a485c90b4a05c4502826503a6449438c87c1134a020c2f381cb0a8243fca258a7f272e) (ReplayFast.packedGroup 6 0x2a644a8813123163bccad1855301ea283477c814d14a6029caa480a5000e064201cc013049900de35c824c802700dc12e80130be2175c2ec84dd06824d840ff803900d642ec33585d90c3e188469782e1252e0d2c1738d3c80d70d0486390c5086e0ffc30c8ce480730d0464e809f0bb2137401c86eb086d00e626e8341193a027c088819f0bae4d840ff85d9218e43143108c890cd6137416c834b05ce135c5c1401384ba00dc26e83410b7e00e4009806b0cd6044c088807300a2431c862937d0d6618041538f590c3e18843af80a1013e028c10f82450372069c182804f05b20ee41a582e70531028e218807b0392090c12291bb013e026c10f8439009e033463d40738222044c26e85bf0d021acc3018fd3078601cc974846908ca0f2c13e8f5906821a049be81810142502411d407389ba04447e98113218e3d643e5807305ce0d2c7568b631bb501ce1a090c7083a246c050951f046a107423c8ad900e60a4c59384e31f5901ce4d789b322961ff43678171026212f47ea406b802600e401b84dd0b7e01ac30188af0d6613741a0843680d7004c01b84dd06821acc0288436802700e412e803709ba1acc051801300f601cc13684312b35004e01b825d0072004c26e806b2176027c05186b3068216fc30c8621029e04e495f82db0e6a049c96a843702f62c5426b8001045a35ca09cc6b306820b9ca6f8ef902ca10dc1cd8b1480d700dc12e86b309ba01aa093d19501ae566a035c3410b7e431c862937d0c32188403582db05ba0d2c15b903080d70ffc03540a38d660d04a2a80a126da036430c862106960b6c1ff820d00d74b540c0401389ba43bc051849b07120f0485884dd0026431c83a40138b7e1374051849b17be43bc78183c120c212441c992fd15ce0e2433590dd0d660ae41a0827906960b9c1bd8221050e0b7400981a71622092c0828bdb00d5028e26e84910cd6437435982b9068216fc08f88210292050c09380290042087c144813902a20b743008f03034e0d2c3d18f7504960b9ca24806b08ba0b3c5db406b88a20b3c035819903ea33fc1498d390dfa324c67b8cf5014624a2167c171055712f409841278286052403c90dd25fa1acc1a08181014210c4248809b019a028433590ef0b7e1a04301823b024e0d2c13c8151072a4ce2093c2e71df23444155403984ba00dc26e83410b7e1acc2fe8039092243bc9b8813d0cd6052409c8127193104e610f828928f60912093c09b0142124433580cd024e04e431090ba8557135c23b4139868216fc34083ab05ba190c3738fb52a3a46ec1b6412782a200ac1bd834a8073431c01c404d84fe053c9838573059e0ac201cc0370bfa1acc12e84dd009a049c155813906824df421b932d02ca00e2155cef90682431430c8621217904e63358341218a4df43108a610a29049e2fd86b309ba0ffc949917d0716049c26b841c824f13741a085bf2176186430f864302f6107421b82ab02ae000423983950871013698180370bfa17ec359825d068216fc02682e7217642fc30c861f0c42190ca8e834b05b20adc7da91bb048a0db425c821f024d01367ac84dd068216fc340833707ca013409c8758809b00dc2fe85fb0d6613741a084d713d6012419f833d06aa013219fc34f1b610cf6272834f1c8901260248dc2866f00dc2fe85fb0d660d043408ef901b234d40b28c31179a0d3c0b88131097a39cc73b84e51b81097619b869b069a4d2419b869b069a431c17e84dd068224cc1dd8e5d0332452c6db87ff265a43743a6825d06ba137c12f8e59193246848fe81650272160a19bc0370d6653e4487433385ee070c588430dab06284a13ec66b0b11097617e89331cb5095693180a10b7e09548e091c307ad00de1a0827d1552515406c825d09ba00dc4dd8a150332472c4ae427d84ba0d0413e90c7135a066426e842f05ce2aa4186884b239624f2186c4dd141a294c193840f05373a0c9418e9484fb03c412ec4dd0b7e09745068b4726921b0455480d9135a1abca6982ef026212f4412425d89ba2cac2df825d05be26b212ec15322a20c9c78f87471e022aa212ac0a106821e0c64c91c723c9094e50782ef130100262ef869b00121b0203fc5df0d361b02004c13100fe002412990c712464f8c93189a884a7431c4d740098012283c4a992f30fe61ffc4a141f98142498c1a0919902fa05fc012819b020900261778009026207e4a619263129907e69318a0880ff16f45a3807e8263068c4fb803314620cdc11085bf026228cc08581f9145244ac51741f9834627dc01993f11461068e098835a8067042c0198989065a04c45198f99145d00ce0988a33006627dca41810b026228cc129893b04ca169434485c50bbe21fc07886a30ff61fe43ff871d0ed21e443ba874d29824cec0d18a230cae10f412e825503f2137435f4255a1e655240538417042a4b9c12a41f9821604c4519893b04ca03c42e286a30ff21dd43ff874d0346288c32b843d04ba1fec3c8933b0b4a53041d9887f110607e40cb94010aaa28ba0fcc10b026228cc01989f7066224ec13280f10b8a1a8c3fc87750ffe1d340d18a230cae10f412e87fb0f224cec2d294c10766103414085df10fe220c1ae82e303f218bc1579401277e058c0b481c316ea4a745f1425d832a3fac1ae41a3826228cc01989f704a62744198810b0b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x59403d425598ca31d466a8cc7194232cc66682bb0ea9090e03d816522c1050626080f080f701ec110906702821aea03dcc9d04aa1aa41219227193a088412a825d064201ec0b18045170501ee0a0822120ce1b0ca688181033601ec065c20d060501ee1108243244e32740a083f720ce534412a825d06421b0c0c0924509fe13f4133815902ba137482a881d019601ec10581b9289608ee45b839d047609e4149897e8477288c30e8299018d032e40e82210486489c64e814107ee419ca6886c3030213fc27e9055071e327c01480cb03ea158c11d4299917a19f44bf4293937a26842608ed084f3158c01ac2391cfe150c56580351552267c531935714cd032e0658b390365099e3718f770301097618b828f05021bcc03b810502fd00d69c2803484ab540c85a424b9a362aca00bc683002d08ee1cf9520845b11841a6421fa5b635720fcc4bf094243820fbd1370f1204c47f085ad0c0e183488741f58a7e4c5429c41eb829e118467140158d0a00520edc265116907563358628839318ac22a41b18d06101a0a0c6871a6900c610f80308097012c06c404582821582006c0450019069e30c87508343119c0b04187972633ba0a8c5990689024e0498a9e8273193c2d3854703d61dc4a2c4127899e03aa089d0c90f7103d605382650b8e10544a587bf0e2e1d947b590f281d30cb4ad190791ded024e0518093142626cc19585a904ee190413340d58a9a2432049c0d90125028e0028ab2812726cc32081310b560014559813109820cb434b80930fc9025619a93b2812704c4260849d06e63be40a6882680ff0fa4335843b2912037a00ac4452a4e0052035c0951422021432d4037897e1a2a018c1db1971002610f9420800b16fc16f8004800f0b1c5884005800e177c00480d9000a1ad412680370cc2176c9be9349250600c47c482b706e2512a01bc0050d6a0d04126800929a6036400385df0b7e1a049be93491bc61abc0188d35208a468401b8fa525ba2c9420e40378bbe158c41880a3045d00c68e0914f23ae3f4c24d841c800b001c01b800901b20d042df937d006200149d8825f00fe11d43fd8791154224ba01ac9c5135d00169be800700622a841a085bf26fa001c2ef80310ac6002417380d90126027c8628de3006a00a4598807b0866059411a8bfd02d218d401b806b08f224644d7800501d1028e2ef82650a8501ae00480070b7e0d0406c80931bc605942ef809f218a0b9c018803500522cc403d84330d824df45fe838302d20dec15b86210c3252a416e80d508a208d42b1905d09ba01aa018d37d0012036400385df06f60884049809f01360d049a490c50c3218846f194a901463e2415b81b120ba0b9c0b481650c6a1b0401b803105ba035407a807f024e04e42e2936b0a8211d43fd87f90f4a1e443c685170bca044c4c7945914ca2ccc4cd40f5800e177c07a4127856e177c03f81270a8214f409ccf4d08d21402093c5c5125e42543df403187060adc0d88529057213742ef82e32526082418282c91ece2ff49d38433023e302401481a10a7a2d4c162839708a211d43fd87a5024e04e401887cd0aaa153c54d413999d233740c38c60806300c467a8fb91a8e1dfc242412796a6044c43b812703f63ee436b877f0e2607542428e20824f1714431879d1535044e2f085e310c6145c54d40f5a4a623f206ac11709b6451457f40a3a29e35647b88b9b1f7a493416e8abf022d024e004837b000e177c1a086811a6a453c08291c1044216fc1258207009e03540c0407f8b4e04c2035cb5316da0b142b48753000a2dbc7ab8df8807320c4a09834f174500de00480d9000e28cc47c8a58806b177443283ae802750c40be400986824df400486b5049a004c00385df01e210a42178131006a26bc4c089a9132e0f1c49140358832177c14d832713fa0bec49a40098026002400385df06821a2401a84dd007245dc9be90c5151226cc30f8ab1153e0c3413b884d14b20bbc2a68a330b8e3a7c9dd84c70e5a1cfc3ee878f053a0c2c30286ef26c900d628280068027004c00480070bbe00dc36084dd1366255c01a8038806f1ad4126806b0555004e004801300720c0401b800680e705f40bf813f23f9004e26e8013000e177c12a813080d7001c2ef82548027001c0048013007224d40cc84e880730c0450940138012001c009824d0d6a00de4ab89b3006b530c5584013800e004c1e887431245004e2e48265042e00d2004c009141e004c03f8006802700244d780130d36001c1939399006e02840358a5f23ca0d2c4af84f3108100de9cc8a3914be4e641e784110d8a257a009c009000e1a6c2ef90bb0c3e1b04426801313f652144ff83cf0d8a24da009c9af04ee004c90f814d064e2cfa009c1f714aa0bec4a940098026002485d861f0c9a001c34d85df0d822134098925d0a9a1fec3fc87910f1a200c1fd82ef132d002600385c5068216fc07880130a06168c2a686390012452c3fd87a50f222c0c28b9495125d004e003937d141226a4a61894c800f004c01b80391552431c9be8093000e0b9c46288c9135a2a6407a8a0c80d74df48638341014207e46259198800f00e404990c7002600dc554800701b2452c3fb8f0712a2283497989ac800f004c01b80391552024c32686b526fa431c8a587fb0ff21ff43b4878d0e0a025446288c9135a) (ReplayFast.packedGroup 6 0xd40358935006633148348a0d0cca1a0c0a783f508ce284450789fd1406113c05382050702330450581df0d5a07d2019c03500d624d435b86b5013200cc069ca11141a283ca3489808133490c0988a0d05f627f2019c6b5006a28440788d2114063fd4019833b031d01ae01a86b70d6a13dc35784cf0132037c035833b01a501ae35a86b7006a13cc27b86af0132037c26684cf0cca28445068a0f1a4226044fe8a0300d6034c17782050066282c1bf90a30ace0774983918701ed037e26684cf029a039c5088a0d01e227f4501808501be0ea2073c6f907e9037e3f283d31f5248fa04cc4cd0d56133c35784f709e613bc01a86b70d6a137404c86af01be0fd419d86f901a5037e35780df029a2abc0788a79231a26c452b8651064e0c3c1e9886681bf034c06f91a1046e1ce44aa82651555037e0bc930719922f74078815318322e641f684c90dd10266266809902a603c2069d4390a3d026619484cd09ba034c55480df01321f9478f846d28ce257204cc4cd18f218dc19486650d0613743ec86911dee3c7c2d087470a1213b41f2814f02c2342c06e80e705c64a4c8be8b8b06b214bc82e819717261e5c0fe80fb02da1bc43ae86e5084202641ed40df8c6e0ca46c48d751b1636346c3819501860ec406f87e50fb21a4477b87410aea10843c4876f0eda1df437f848510ce131206fcf1f08da454419d89ba81a70ca406985a506524bc452a887301e1034e3f2846d01e102f62ba87e881771ad435b8aaa8037169400d403581a600d2054c2e3064a0d446264035806a02ec4994035806a03bc84480df01de02f41988163015102f607780df09ee02f2077c0df09ee03bc899816727d903be06f84f7006a0414866915d0dc603bc331928f0645041606f82fd006a13dc27e84ff0d6e3bec92291dd02ca059c14681e7020a04547aa83f9167204c208ac46f01fe08e452d8e1913a90416082846f01fe08e44a04105870e3d541fc893f12a2253c4a981390261037e05d80df0286045407380350d6e05ac713914f020904560a181550246037c35b941301da088419a941126f604547b48afe82ab048c06f8035028636dc2679419282e12520a1c12301be00d46db8d83030a32b2091c0df006a048c26787a720d203da091c03520d244cc7f485010246123c3ab4123a1be165207fc1ab1aa903f6038810481ef360ca078db681bf02ec17e80d3850e00d489d40bd86624fb205dc035215502e67bb81792342361404dccb3030a370a01ac03501360d0c357833502fa05ec8d08f77167500d68ad84fd09fe026c35486af0d6e1ad405c819d06864efc1bd833520e24334211807b0c42470407b8271041e081c1ce91e905fa00d205cc2f5033a13f427f809b06861aa435786b70d6a4efc0f8837b066a25fc866842300f6470407b839d0526288c14c861c81530a04397409b86860c5418b809b02c61cbc17e86e3248a06740b284fd09fe0c640ac815d0d521ab435786b70d6a137412e804b23822e6c07b8271040e50f40d78f730475026e0aa831502ba05341a186a90d5a1adc35a804b0136121c21d8b07040204c40548aaf12aa2aac4f28a9d016318e432982588153129c9d586371535026e35786b501524b749fe81812342026a054c6b50a024d9c054809b81362e8a054c6b727423e9204dc2fd176e504c4de897f09820a6204ac09b0152025204dc0a9192a02dc6d88601013602840548c95016e36c404d91c101a502a68d0809b984a02ec78180bc812b29146f980b9192901361f9804c807703cc01d408f855e08443874067811e019c04a84f30d7a0b9c26a409581fa18040338095103a4c1c7f48038812b18049d980fd01520a04216842b012a023c18e907726ce026c2fd860105220aa405880df1062507405b8c948153023c03380fd013602a207ec5f7011e053c27f80fc811f520c047866505021aa487e80ff02c61cba07fc08f0d521a9c30086b7005e1acc04d824d2016319ca158c2681bf2e2c5d0822f106207840fd83b501fd023e343814f05020eac06f812308962b4c04785f70962005a06fc067029e00bc34382810756176477586c880cf0a040a781430a22198c06f85d900ce4dec140814f0d9201940df87932785001e343827d05020c847a98007035e056406641438d0e08842c8828106423d4c0a78143084e0d3413e850705c9050e2fb814f01f900ee073803b04120ac204dc28101360ac40a482b504120e2204dc143054d025617b82f9009d018e0ae806280f7088412e8321277e090c634809b276216ec04a825d04420c84147807b1f56001414390cd277e05bc06786c3038a13fc1058a49126638ac73c8e751a1e36140588e7f19be0ed406289cc8417484409889331cf6399c1f38e74838b13f48e940e1898204c204dc29b04ba4efc1108321050e09e403d823f1f560014067809b00f2066c569900b06420a1c36186bd002e411c2188ed1134239ea04dc22104ba0c84143828f05364efc13c91eb00f6026c0158fab000a4334310862702de18c4067819f09fa13fc070820b070607141bc838e84170db492c859319d6492c8238933006903860cf82790c62082c070838f0de60db42ac850f1e5e411c12a89331aaa06246c2429b84ba0884190828700f647ac147809b00560014121868706ce152c43786ad0d7509e60a287e284bb)) (q (ReplayFast.packedGroup 6 0x141274217800a340a107c0051a09082e002853080bf001402f4207800a1c22102c0051345080e002899283fb00145c441ed800a1cda0f3c00512890776002900a83b7001435e41d5800a23d20e9c00511b1071e00289608377001449641b9800a29720dbc005143906ce0028982835f001456041ab800a25520d1c00514d1063e00289b6831700144df4185800a2aba0c1c00513c905d60028a9c82e70014552416f800a29e20b0c005136105560028a108287001446a413f800a192209cce911d320fb46214127a3422e8a091ce871d06137c742411f827e05bc7e99066822b0a24a3d4031851200c2085c3250259015e00280571366042c00d8260821700144bc8981135e098c4d84057935e015c4bc40e7800a039a083c8bd123d032e3418b3b036a20d43548596817b042c2e880bd0196041205ec005099603ac0a6805b279e11143358471020e04541cc80bc822b14040c9818b0d45042e002805b099602c4a378409279e03ec08280cb073214040c98a55132e0bbc84d40cb800a016c04886491ebe16742c684cb03ca009407580b1091e12349fe84fd09f2042c0c091a10786032a085c16d03820f0c4e34105800a02f207dc00514ad03e60ac90708153313471380a906aa38ba07bc80d049103ce35e86632a0d0056268801481df130c085407d829e42ac03e93be81cf177c05e407f850e01fa047c463011e4fd206fc32706b1036e5a08c3b1cc9024690f84cb011f024404740d585de30fa069cfef0d4102f635d801b0d8502c61f9805a812318c414480f3052d01de13385ae80b7034c265801b09fe13e490f93cf017a41dca37834900b624cc72f405b81a613fc27c8f5f2096132c9e780bd0162180490f801b28de0d242fd8fa5023e01dc02d90771eee024434284dd08a2053c0b982b102ea106c0b68c8b16da2c042788cd119ae3d5a069c4cb01a6035428092dd01d5035626586e301d5034e06980d500361aec173834881ab034c35b946f0691034e06984cb1ebe487c9e7809102c6035406d8167099616742c6805d1d12037c8b983610636102206fc48d071d036e90f84cb02c63d7c2c6946f03ca059c0dd8e89081213f41b040d5a1ae0bf410481670721034e26586851ebe16342c9808d1951032e12280db0372013a05ec4cb088a5534237934b0a0102c6265921d243e1b8c96e8aff1f49023e335850a810709dc31d87ce80b3394c3578e4c806b028417e833b2882032a00dc01b006a1adc35a80bd00b2273c49a8a11141a348417586530b4a1724058826501a6447450440158cc64f3c00a40598d6a006c02c89e5017a18dc35b89e1292e24c202cc0bd003600d435b86b50d06137402c8aab01aa0c9419389b1029e02641c080f102a6020c31c8a9d0b76432c87f81c702ee4c4c04794350a46189c63c80df004e29e413a810d0c461abc69240df899e11aa041c4dd00b226c40a78aab0ca619fc0418a79099e037c86590ff02ee4c4ca1a846a81bf236446a827b0ca60bac33f89d3153a43c4281821c81ab137406a805984f6194c17586370652114c36e95890e621d243eb87b500b20b0c1ab835921e207ec06083b51eae060c9cf88c4817b006c01a86b70d6a2aa44f18a0f155e02f44a982571546176c3308b0c81ab2aac4f28a112a12255205eca0f06522aba04cc283278606fc15782030e1d020e13d843d0afe219c21e831080670cec19994410105006e01a86b50066284401a8033126a1ad435b801b141a17241328a0f1a42034c1fa83f30892111c078809901aa243405dd44d1411026619288210666020c07094331efe153450440838b8202840f7806b80120ef2019c6b70d6a01ac555806b0036114415c86b7065200cc2d68951118a06cca758a5303da03c2019c6b700d6254435b806b1552006c0198fd080d7006c35a809900d6020c2d2912501be26ba041c6b50036026403589b129862aba035c6b500d6006c04c868307ea0fcc21d80f101061c3452b4083865216940e981db0e321d243e082e301065674a6081cb032610340ea8500813302641f9895501e221cc49f40999246255431f85a504ee0c9c8478033829a054c09380f0803701ac01a86b70d6a00cc04c80bb017a248c446802712a646fc3f28f1f0612086c2be83270c7e169413b908f0fe21d343f5872b05de40ac1ab8359053a07cc0c991a90a021bc4206870b003615340db40bd817602f44d789b101bf18dca4b40bda5e61fcc3f891bf111902ee26e8aa90176223453a80bd239626b205ec0bd0b5a194431b83290326037ca33873d0fe61cac3c687f108261a4c4d6827705de15c414e843d15e21bd426240df817a16b43288637065205344d6827705de1d9c2b88b550876127c07c84b506fe28da05ed125135902ee4b7892b103e206c4ad83290c7e0bbc20286510e921f5c179835706b2568c77980c103f60ed4392409981761adc04c8aa907ea10ec01980df14ea068c05e833901e1037e19485ad1dee1f944a88d1514a502f60a9832910321f949788577017902ee05d809987ea10ec019806b0d6a02645578a7912aa099410b8a570e1a43cc078871b05f60e043d581a32ab2089444b8aa48133009c19485a50132074c13285c90e921f049e040998cca254c4a3893f10e60814078894f07024f3c2ed81df03e900ce01a89350d6e1ad406986b50d6e) (ReplayFast.packedGroup 6 0x57e136810480f70cd403d4149804e21c2099c01b14f5048600d89b2823f006c4ab411380362962003c32f000d041e00d80a28203009c10240f984220522072c66b01c903d634185ea81bf4bcc177902b00e6037c1ab81f30de2065c391826a81df079c34e40e185a23dda06ec12f026637da068c02722ad033601381a281771c4413540978cd214da046c217049901160c080450151021e2d680271a2a102a039c27705de41ac1ac91a9053901ae7aa8241054500a62ce802500524f4428d81d68097164c2ce866b08ee11c42469049212632aa019c7f10ffe3c2a016c02721ee1fc43a6825a804f00cc01380f0800f0884343827d000e06fc0664027805a012c01382f501c207da025c027005a00cc196804b01e226cc17a93bf160e28cc54f814d2791012e00d802783b6012c019802d065a0c9411094d1004e01ac17e8073063e053472e832d0066012c03589af181626f411d90eb1ec63dba039c32d004e00cc025806b005a0c94a6880731816041c45e823b0f3225da042c14d1edd01ce0168027064a53440258033065a01cc8388273010a1914043897a810b00b419689af0c6e0c94a6882fd00961a1c042898d1242261c7f280a7132217642da808d0d5e32ca042c32d135e18dc019804b00d600b419294d120321fac3f786cf010a021c78d8976810f0cb4016832529a226bc31b8033009601ac80c87eb010a1e343998653057a43c40e585412896021c0e78922810f0cb44d7863720321fbc3678f1b133902163c6873312fa249c32982bd21e2072c0e785412896270a039c32d004e26bc31b8033009601ac0a6807321b2012c0984073805a00cc0b84027805a0c94a68837b049e012c0198281090e4efc855809901f203340a685b900ca077412682bf004d012e016832500e60a0411085c106f6012c3d180f90f06164c0e181bf0056076c127880f090e0d94068407381b200b2035c2030982130c4dc405584de3ffa013c02d21562c1c1278487087651c40198533229a19d4039805513c22774013863d00d61abc124406b93d2129c5114055806601540358a23094e18f45384073809602841b4406b956e2ae44ac815f15690156019802d040249fc3c587071e1900d62a888048067042c016c02d049a021419480350066416c25f8131141e05dc0778a3c806b0ca402a8a12806701cc078402d80e601540428329064a01ac0168033006a021c0984033864a0ca4042805500e600cc03540878176283a019c02d0066025c0438130812f0ccc41080a103de090c3e840879a42283c04387e51dda025c50940bb8b5a28f45094033869603d2016c14f04aa05dc2e080a1288200d4008820d006600b406e81010b3650440bf931b08ce03b4165866b09b631240908d18802705dc2e080a10022004a035c085064a205c03980bb00aa01ac1a8807304aa0d2c6ec80f589ee3ad2035c085064a205c0398055020a01ac12a834b1cb901ae2da80a1084e01aa05dc1770b8202840088009002613fc1de40879a9a03c2039c073010e015404283290c6e284c05d8113049a52dc05881311406406438f80f48227193431b89fd10f604c4887817701df16a450440bb80aa0ca4509864d010e16d42ef83250176093407780a107b242fc49a85f313fa01840a69096817701541948a13010e02140588a0301ea1fec3fc87ad0f1a02ec50490ff0a82155c50587d313f903d682989fc8177140c1948087296e04c4042868d00aa284c31b85b50d0a0c9433c80bb0132273c0f290f113fa15148a585d1079e282c3fb84f705fe175c0ec83a28177193413f80bb100a025a05dc5b50d0a15042a28a0b0bae2d9433494f30896113429b81df08720a8429a4097aa1a24d2043c329141a01cc02a80850652284c04b80bb157901ce1948a0e809b1a14410804c80ab015407a808500e60c9412e801b0262130c04383f30581021e33185b50bb21a0c0a78509022616244108449088e1d6421c811f002e05f404383e082271a0c1a2808d048e06c467e4055810a03d40398329064a09742da85d90142002402a83f50582283c07885d900aa0fd40e4407380360934039824b026101ce00d8085065205dc32f824d00e634040898a0280e70c941948085003603d449a80a102ee03c450190bf279a10940399367164227f41fa80a7068a1b7cab689ce8393053c2ec80550a2212fc1114055889201540e4422382ee24d42d985d9050a015400b822315be282c4e7922f141104d625f80f081eb03d41948a0c81eb03d4194801b049a10544fe40f5810a0ca4130813102ee197c042832904c204c419285c10142002449a85a529821f0c3df87730eca03d407890e513f903d60bb8a09217e4f341c081e529d642441b783bf1642093409a938b23f203d452842618b4a0ca449a94c10f821b34690905904bb006c126425983fa02a212bc15d1df100de7c986cd006d095607080f0849f189c354913a84970ca450784c3065243ac3f786cf03323404273413587e60fd426c4113897e3f543ca8f930d9a044a048c09100b5042623f8b9d1a6e104c0848134849335bc86a8ede8243358466084ff02423ad434f8eac848b4fbc0784149879205240274243854a554a079c1e523da06fc8dd82b50b6e12da002c00501e508fe002824a8477001414c4237800a1022112c005091108760028d1a8437))) (q (q (ReplayFast.packedGroup 6 0x85a015c24d001e00542688017004608dc61886af26ce05fc3cb8f2904b1008e0ae8017802a134400786af049a00ac01180168057456c00a932d049a1abc35384d10056003c0e78683007232f4296915d115e014491c813f034e009412181e28073064c10b847b004e1a5466581a307b20182015c01509a2003c357824d0056005c0a280d71e62033c2ae92df04ce33f41078cbc8057093400a86af09a2003c064802381ea0ddc00cc20f0085005e00a8019002a1abc00a84d1260e003c65a821708f6009c0cc869506fe332a00ac00f039e00540118017007200f404e802b16760b4c01f84450a22549c09f8b2301c900fe0e78015002e00e401e802b16760b4c332924300460934007868303ea223c01f8c5f0ae6187c25a404388f6332c3cc8c86807f066427d847b1bed00ae0078017049a1a0c015841c807b005400b824d001e00f4404893305fa36140248fe9013500f60e78015002e00e4921824d001e00f459d917f0236317c02480cb126500f600a8017049a003c341803d290600ac49982fd009100f60e78345007348cc2b2859505e206d2015d04b236a022c1254017802a003c25a84b7248603ac22683df2472093498d8c13041e36546b6818919a9005600781cf002a1ac42b28627049e005c015803f02c61cbc11b8e88805709340b3841d26ce32a200ac157008600e40b3932d002a0ffc0a2919501e5005601c8165002e05740ab815b007a099c0b381e502c64f3c00a824d001e073c341805d046e06c41d6802b0d520454499805880572c9c02b89af27a200ac771861c807b073c8fe803d00874f3c21c403d8446317a01cc017002a0934007841d040e319c20e82011fd207841178bb7042e07ec1da84e1004e025469d8dcf0dee05ac5d04017802a093400780ed0232450403c8071279e1074218843904f9005600781cf0d0648cc2228441297a03b400a807500e23e945c38599027e09bcabf4015839e48cc0078441088a52f412686830dd600540ae954302a100561ec953f0839003e24892fd002a03e41e49371027a051c268800f2a26411c59d400f89a21114331847703be073c919868309da005c25983dd209208140078046802f080c268905d00710056248844509a2073c919866325fa1a0c01e822321ba010c02a807b06ea09043c3825502ba246c0ab801502d209a400b813f011d01ee99f849080ab12447ae92fd092211141ef83dd04821e1c12a8233001e51cc023c13f0755010ea8a8490807b124426884450b3a12ca015ca231332063c57a8924802f049c0c0400f86260b5c1a24007804e3a1a002c005066a0884003937b0362026403e4007801e00149df81592906088419a8f5306f61a1c0d8805500ce005c1fe803d0c66058c0818169038600ac0278265069a02b40ed80f70742080c0038be109ba0d9c8a084db00862e7c06380dd23aa08ba00bc335000a019c110800f277e0564a418f53029e0dec343834d045a001c299836b04e6005c2008130802f0284098400f800a088419a8f53069a00149df81592906088419a8f5306f61a1c00388212282003c0b48165234207ac42382350a66019c26d8ba3176e20c416a835307ce37ca007c687000a520c9df8159000e0cd41f182210362019c26d80f728362ce2002c00f0036003c0428221066a4dec17e893303e2036400281fd03ba3972002c07b04420cd49bd82fd126606c400b81f100aa03641bd8005015a011c6c283171a22219452784470a2101ee110833526f60bf449981b1002e07c402a837b023a134c0569413038a067c03d807902fe080c33b8ee301fe08e40dc40479966026c0c490cd1aa9003e12b812f01b2003c0538185004e07dc51d829e801f0364098810f025e003ca54862703ce24cc326805f0d3a1fe4399878d0ce215040c18161008e3e4410581cb0419011e0c1816103563e4450f81cb047605ca007c10f025e193412b80d9050e41c40a680f107a2011c30d87f71f2648fc0b7800f01f5043e097805f04ae043c2d680f1098244b2097c0a3010b0cd4037810f03e203c46a684c10fca3ea40978287010a41c2097c93305fa009c728410f81b204c2023c0d9050e53c48a58047014f09140c24047850e53c48a5804703ee3c42023d1230435003e21a8131057206ac1e9814d09521834a7b87fd0e0a1fec3b484430c220f54228818d2a92029c8728195008e06441f5810f0d4a1bec10a82190286003a092c15d0695037606e8b451b8503860bd80ed2a3d005600a823681bb04bc09280dd02562df469d80e119f10a26025813e850b13341a5410583f61b6a00ec2770c7e009c00e405580aa041207bc0f70209019e033810484fb22240824017802e041213dd4b5020909e6ad2810484eb54ac08242738d920412017c02f020909c6a5b810484df231c082426d87320412135cf850209099ea59810481eb03d40824265a0ce0412130c9030209096e201810484ab33ac08242518b1e0412125c591020909261e18104848f09440824243a2ce041211dd4270209089e11381048447124c08241a5834a0412108d363020908368108104840b155c08242038bfa0412100c5fb020907be2fc810483bf17d408241d98be204120ebc5ed0209073e2ec81048393175c08241b18b6a04120d1c5b30209065e137810482ff1804082417d884e04120b8c42d0209) (ReplayFast.packedGroup 6 0x1934599801d0faa3bb48ac80051269006e00b8013004603c414880470a82081400d80050c9e00b41e28018802700a42a08013007206e42e880d514ed004e00b80270052150453b82ef002604ca014c029002e15040988021001218fc01986571fea001401d4033802e008400481310a8200bc32880e88053005c0eb8541052200cc01c80090cae088c10980630d421fe43fb878d1e0e0c240144033840608042a08033005e1944073863f0522009cad187d70fbe3c1c36687290e9a40ec06f80d90142091c01b4033840608042a082910baa009c0198fb30fee1b3481d80d90142091c50c403b87de03a450b4033a29645ac599402b852a345a009c637039a1b1c3eb856f24510026002800782aa00e40008007135e062c326800902a61a8489387f71e0e06ec2518100801300e4000802b000f00e41938277000e193431d812901120bbc90d86170a421c9c3a387d5053a0d5c59980e3018207cc1da958527320752003c32700724e640d7400181e2000400380390026055414580088027001c01c818522961fdc7c982810662004c022814d094a03ea009c039030a452c3fb8f930662053c03f8032800f0cec002803f0002001a008d399141d002e26e80168003005c0258009000a000413f8227044a050408383e3014e03c40aa914b0ff62cd40d5400182820002004c00509ba06c419d814f02620284a208177002209e40be80132886456c1358009007e014c1b1931f077a51942c584fd09ee058c1fe81a100ca03b401d91a72082501c3348e89019a2d746608ead1d62002c7524013800a0cec009404b802e012613880208003000411f40478002024a022c0010639010e000834c807f00041a5403d8002136a01cc001014500de0008a1a805f0004558402d8002284a00dc001154d00660008956802f00040ed40158032000600a81ab002a03ec00080f1000a0554381825c802b006c1268001026a005c00a802d005e0cc40988067081e009c749402d806e000409a802d135d005600b8307000204d400d8a55004e03443f8874d2b2e005200bc03914aa00e44fe8263002d00e601b8038805b00b400b4037807a009c01b87492b2e005a01ec00101e100e600080f103f2283a01acf7701c100ce08380fb210605ba018c0f127322602015c1b32732062a014c1b7166606ca012c9af064e06da007c327004e003a011c4cb0005008601281850042009401181310006132c9f386a10ff61da407d85d1014a050c0b781d30ff21e3427784f7093a1374263878f0052520c10e827f0676089c02681750c7216ac01a8b290aa6042436c402981f617440a181d30d421fe43c6816100561f1c59982ef0052041406940258042000c26593e7004e1a843fb86cd004a3bdc0984025804e000c01084cb27ce1a843fb86cd207600940988a9b0b5a1a44037827f044d009600184cb14ee137435087f70d9a1fe43ba87fb0ed2009c019874d0262233452a88d113c616b42e8810d0d220294303860905da116422b8d49074e0ba2011c0210006132c9f386a10fee1b340118027053d008e001802109964f9c35087f90e66006c011818502de08fc0c185d329060582011c18501f6000c265816f0042174400184cb27ce1a843ff874d0fee3c1c3fc878d0e561fec3b4813103a6050c052802308fa11fc012805f02c22ccc177802b127207ec36a86ed00e6003a015c325025a08da014c2ef0252569c0858154804b09fc1e7800309964f9c35087fb2906055411381752ace06aa011c5d1000613bc75787c702c2520c142402183e2006c083811302620d7c509808712ad0066002834a80071a1400c81e5033a066c9e78021003607c4015802500b602c4222866b068e3d7c0758237004604fc2c6816702ca00a412d806b0a4a06f41c781a5060a12340018131027223dc33680bd156100ae00c827b02ca490a012c01903ca0094141833b036206fc3e28008804b00640f28025247207c400d8021263608dc63581670696339a011c0911ebe0794222828900b5006600c8f5f0b3a02449e781e500b6111409f804b0222008c280848d0062013c0e08249013e09d2011c05b09f209b200cc01b03ca008400c80af1676049465440198032006c0f8834a80334c1c0f28025022e04749fa813b0a02008403880ab036a01e49e78c6f00320204853837d1d4204c405484eb02da0fc43e44019836a3ec458981ad056608dc744816d04e9005e00d800101e2005c1268015033203ec2c281aa802f09340008015029203c200ac001001e009c1268015002e1d2401b80f0802f009c0cc8359000a094a00ac005001e0934507813501a21f947d480f1139e27f422d83f4801f00140aa400381b604c2000c01b002a005c00781cf004600ac0b181670006465435781ed03de09340008123046e08a41564003801e005400b84ad005600e4126816502ce134408c81630d5e000c013808d1c720d3c72d40039d0a00641308267212208046788d131aae000c74040398aba3cc2015c017001e0054268802300560c94257814d039e1a0c12686af00723ca41158cd108f6340464381990e7500e600a86af049a005c007802b177209340b6816b26ce081c1008187043e53946a284f1198613841da81fb0dee34c2015c015002e12b401583f509a21b7c126800f0d5e00e482f91a1008900e610f8797004e)) (q (ReplayFast.packedGroup 5 0x4c00180090c7e09dc9cc81a90901003600b800b005e00440be90a304aa097c002802d11220062005c0170026000c0058131001a050401c400d802e04c4009800300160a4400a8277001a13042d6882b10b61f944af864d2435003600b80130006002c00680a6802b001400a800d036d005600b800b0262004c00181408027005c0058013026200840a080088027005c00d84f3002a0044851825504be004c177934f023d006e00a80050059005600b801109e6428c12a825f0026001400a875b05de24e200ac017002613cc85f801d0011004e00b84f3000a00bc00990bf001217545074013802e002c01781310042002426085d5002e008450b400d8c9a001407787f90fee3c1c0aa80170016193433d8277105a184c041830b093e00840e3400b802e039c003801f001a0b2400982cd00163fa4034813b034a08240f482b91c7638747068cbf03a202dc05d400b801a004c148801f02760c14104801104a209d4073800b001a004c148801f02760c141049293000e0b241668011057246840348e3b1d6e3aac70e8e0d076603140e887150ec2107c03680b31d69003600f82911eb20034002803f0036008a006c013001a0cd400b803f1c7639741aa8dd909ea3ad2006c00d002a006e0158e5c801b0044009801504a2001c00d80150022004c1088e3b1cba3adc7558b431a2e0d540e483b303fe08f40958fdb1c3a311c0068d8c8037485401140138036004a011c03f1d0d004e7818013002a3634a558dd88027005c0bf8013217e0082009c01f004a00a47818033000a07bc0ec8023026e001c009803c8047002c00b801f01da004408b933708a2008c02083e5178a2c645fd8b79180a02d433688cd017d00ce00b817f0a0100a600b801f005204f424682488053007c09e9141260e2b42012c2910f95007e0148025052246848ad80af015a05e400f80fc805341a4012c01b002a539200dc01709ee005475a4007800a005c00580e7052224cc17e8043003639640088e610766397401284f71b6e030c00383e301421084619876d0dc22e62003c01705220bf449980431cba04c40108141000d0096021829112660bf472f401b802e13cc00d829105fa24cc0148025000a05b400b800302e2417401a9412805313fc00b4025802e13cc00b8003003605f40988171052224cc17e800902fe4174a09807704620504275401b8086005c27f829112660bf400d80b90b29006e27980168027052c00b4011803600bc00b801b0026008c1488011035e00140db80252731004600280170036004c01180110baa285a008c0270022006e2a0801b00722ccc3ea8eed229600e200dc5410036) (q (ReplayFast.packedGroup 2 0x5f485180a104aa002431f800d000e14043ed8249091e4f9c9ce8017001605f400980070a0211e400680050eb61f1c5074007802e0044005817d214609540af81970362164c2cd848b002602841fc8005033600fc1db904113fa005c003800b02fa428c2c9801104aa065c0af80a107f2066c1db8097001a) (ReplayFast.packedGroup 1 0x5c02480170006001c01380010242001401840078012005a001c00f002e004400980030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30323 : (runProg 6 (evenMask 217) (s30323,get4 s30323 0) p30323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30323 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3934 u42 42) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z5540 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1976 u110 110),(R (R Z6690 u47 47) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u128 Z2905 128),Z7495,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4474 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R (R Z5763 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,(R Z6929 u47 47),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7734 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4668,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1444 u124 124),Z6042,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2502 u110 110),Z7107,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3460⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5330 u42 42) u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1762 u106 106),Z6350,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2732 53),(R Z7340 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4246 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2056,(R Z6784 u31 31),Z2056,Z2056⟩,⟨(R u121 Z2934 121),Z7618,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4538 u103 103),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1314,(R (R Z5779 u42 42) u106 106),Z1314,Z1314⟩,⟨(R Z2316 u47 47),(R Z6968 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7773 u31 31) u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5196 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1498,Z6106,Z1498,Z1498⟩,⟨Z2607,Z7173,Z2607,Z2607⟩,Z3547⟩,⟨⟨Z811,(R (R Z5370 u103 103) u124 124),Z811,Z811⟩,⟨Z1818,Z6426,Z1818,Z1818⟩,⟨Z2753,Z7411,Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4298,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1122 86),(R Z5695 u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 Z2100 57),Z6842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),Z7673,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4570 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1366 u31 31),(R Z5835 u124 124),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2356,(R (R Z7006 u31 31) u47 47),Z2356,Z2356⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7803,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5259 u87 87) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6186,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2666,Z7220,Z2666,Z2666⟩,Z3595⟩,⟨⟨(R u86 Z897 86),Z5396,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1859 68),Z6514,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7440 u110 110),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4380 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1187 32),(R (R Z5735 u103 103) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2224,Z6889,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R Z7703 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4592,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5962,Z1393,Z1393⟩,⟨Z2467,(R Z7044 u31 31),Z2467,Z2467⟩,⟨Z3373,(R (R Z7849 u47 47) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u79 79),(R Z5290 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1689 65),(R Z6278 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2705,(R (R Z7262 u31 31) u47 47),Z2705,Z2705⟩,Z3651⟩,⟨⟨(R Z964 u87 87),(R (R Z5469 u42 42) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1919 u103 103),(R Z6614 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2875,Z7462,Z2875,Z2875⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4210 u87 87) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R Z5545 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2001 u47 47),Z6716,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),Z7520,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4496,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1276 121),(R (R Z5767 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2267,Z6934,Z2267,Z2267⟩,⟨Z3158,(R (R Z7738 u31 31) u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z500 15),Z4688,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1469 u31 31),Z6058,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7119 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R u15 Z716 15),(R (R Z5353 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1771,Z6370,Z1771,Z1771⟩,⟨(R u117 Z2738 117),(R Z7364 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1103 86),(R (R Z5666 u42 42) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2071,Z6812,Z2071,Z2071⟩,⟨(R u121 Z2939 121),Z7637,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4552 u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1328,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1328,Z1328⟩,⟨(R Z2321 u47 47),Z6980,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3244 128),(R Z7782 u31 31),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5202 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1504 32),Z6122,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2613,(R Z7184 u110 110),Z2613,Z2613⟩,Z3564⟩,⟨⟨(R u65 Z843 65),(R (R Z5376 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z6450,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R Z7425 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4308,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1126 86),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2125 121),(R (R Z6853 u31 31) u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7679 u47 47),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4575 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1373,(R Z5854 u124 124),Z1373,Z1373⟩,⟨(R (R Z2374 u14 14) u42 42),Z7016,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3323,(R (R Z7812 u47 47) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6210,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2674,(R Z7235 u47 47),Z2674,Z2674⟩,Z3615⟩,⟨⟨Z914,Z5411,Z914,Z914⟩,⟨(R u68 Z1864 68),(R Z6534 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7447,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4384 u42 42) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1202 32),(R Z5745 u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2233,Z6904,Z2233,Z2233⟩,⟨(R u121 Z3040 121),Z7710,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4612 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1399 32),Z5978,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7070,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3380⟩,⟨⟨(R u78 Z683 78),(R (R Z5300 u87 87) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),Z6302,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u124 124),(R Z7279 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3684⟩,⟨⟨Z970,Z5473,Z970,Z970⟩,⟨Z1937,Z6634,Z1937,Z1937⟩,⟨(R Z2883 u64 64),Z7468,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4215 u42 42) u87 87) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z5549 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,(R Z6728 u47 47),Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R (R Z7561 u47 47) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4512,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1288,Z1288⟩,⟨(R (R Z2289 u106 106) u124 124),Z6940,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),Z7754,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z529,Z4714,Z529,Z529⟩,⟨(R Z1473 u31 31),Z6077,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2574,Z7126,Z2574,Z2574⟩,Z3501⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5359,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1789,(R Z6386 u110 110),Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z7380 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4270 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),(R (R Z5670 u42 42) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2078 u103 103),(R Z6826 u47 47),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2944 121),Z7646,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z334,(R (R Z4559 u42 42) u106 106),Z334,Z334⟩,⟨Z1337,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1337,Z1337⟩,⟨Z2339,Z6985,Z2339,Z2339⟩,⟨Z3263,(R (R Z7788 u31 31) u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5212 u42 42) u87 87) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1532 78),Z6142,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2639,(R Z7193 u31 31),Z2639,Z2639⟩,Z3574⟩,⟨⟨Z864,(R (R Z5380 u42 42) u106 106),Z864,Z864⟩,⟨(R u4 Z1836 4),Z6470,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2781 117),(R Z7431 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4332 u42 42) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1135,Z1135⟩,⟨Z2189,Z6863,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z7693 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1379,(R Z5860 u124 124),Z1379,Z1379⟩,⟨Z2439,(R Z7023 u110 110),Z2439,Z2439⟩,⟨Z3339,(R (R Z7827 u47 47) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u32 Z1618 32),Z6226,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2680,Z7241,Z2680,Z2680⟩,Z3633⟩,⟨⟨Z938,(R (R Z5444 u42 42) u106 106),Z938,Z938⟩,⟨(R u53 Z1879 53),(R Z6554 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),Z7451,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4406,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5755 u42 42) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2238,Z6910,Z2238,Z2238⟩,⟨(R Z3074 u64 64),Z7718,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4636,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1412 32),Z6002,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2487,Z7074,Z2487,Z2487⟩,Z3417⟩,⟨⟨(R u78 Z690 78),(R (R Z5310 u87 87) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1718,Z6322,Z1718,Z1718⟩,⟨(R u53 Z2722 53),(R Z7290 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩,⟨⟨(R u4 Z980 4),(R Z5500 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z6654,Z1942,Z1942⟩,⟨(R u128 Z2894 128),(R Z7475 u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4234 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R Z5574 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2044,(R Z6770 u31 31),Z2044,Z2044⟩,⟨(R u121 Z2930 121),(R Z7579 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R (R Z4516 u42 42) u103 103) u106 106),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1305,(R (R Z5775 u42 42) u106 106),Z1305,Z1305⟩,⟨(R Z2293 u124 124),Z6953,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3209 u110 110),(R Z7759 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z543,(R Z4726 u124 124),Z543,Z543⟩,⟨Z1487,(R Z6088 u110 110),Z1487,Z1487⟩,⟨Z2585,(R (R Z7142 u31 31) u47 47),Z2585,Z2585⟩,Z3538⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5364 u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1814 u103 103),Z6410,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),(R Z7395 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4280,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1117 86),(R Z5684 u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2082,Z6834,Z2082,Z2082⟩,⟨(R u57 Z2948 57),(R Z7655 u31 31),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4563 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,Z5792,Z1341,Z1341⟩,⟨(R Z2346 u110 110),(R Z6998 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 Z3304 128),(R (R Z7794 u31 31) u47 47),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5234 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1536 78),(R Z6158 u47 47),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2661,(R Z7198 u110 110),Z2661,Z2661⟩,Z3589⟩,⟨⟨(R u86 Z891 86),Z5390,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1851 68),Z6494,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2785 117),Z7436,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4360 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1153 u31 31),(R (R (R Z5716 u42 42) u103 103) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2215 u47 47),(R Z6871 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7699 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4583 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1389,(R Z5869 u124 124),Z1389,Z1389⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7034 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3353,(R (R Z7837 u47 47) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z633 78),(R Z5277 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6250,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2695,(R Z7254 u47 47),Z2695,Z2695⟩,Z3642⟩,⟨⟨Z943,(R (R Z5465 u42 42) u106 106),Z943,Z943⟩,⟨(R u117 Z1905 117),(R Z6594 u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2834 117),(R (R Z7457 u31 31) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4418,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1245 57),(R (R Z5759 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z6920,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7724 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z440,Z4648,Z440,Z440⟩,⟨Z1423,(R Z6018 u47 47),Z1423,Z1423⟩,⟨(R u128 Z2497 128),(R Z7079 u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3424⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5317 u42 42) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1741,(R Z6336 u110 110),Z1741,Z1741⟩,⟨(R u53 Z2726 53),(R Z7303 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3725⟩,⟨⟨(R u4 Z987 4),Z5528,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1972 u110 110),(R Z6674 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u128 Z2900 128),Z7481,(R u128 Z2900 128),(R u128 Z2900 128)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3947,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R Z5542 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,(R Z6694 u110 110),Z1984,Z1984⟩,⟨Z2908,Z7501,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4475 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R (R Z5764 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6930,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7735 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4676,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6046,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7108,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3462⟩,⟨⟨(R u15 Z706 15),Z5338,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1763 u106 106),Z6354,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2735 53),(R Z7344 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5663 u42 42) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2067,Z6787,Z2067,Z2067⟩,⟨(R u121 Z2936 121),(R Z7620 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4540 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1317,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1317,Z1317⟩,⟨(R Z2318 u47 47),(R Z6973 u31 31),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7778 u31 31) u110 110),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,Z6110,Z1499,Z1499⟩,⟨Z2608,Z7176,Z2608,Z2608⟩,Z3548⟩,⟨⟨(R u1 Z814 1),(R Z5371 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z6430,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z7412,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4300,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1123 86),Z5698,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2102 57),Z6843,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2977 121),(R Z7674 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4572 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1367 u31 31),Z5838,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2362,(R Z7007 u31 31),Z2362,Z2362⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z7805 u47 47),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1592,Z6190,Z1592,Z1592⟩,⟨Z2667,(R Z7224 u47 47),Z2667,Z2667⟩,Z3596⟩,⟨⟨(R u86 Z901 86),Z5398,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1860 68),(R Z6518 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R Z7441 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4381 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1190 32),(R Z5739 u103 103),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2225,(R Z6892 u31 31),Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7706,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4596,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1394,Z5966,Z1394,Z1394⟩,⟨Z2469,Z7048,Z2469,Z2469⟩,Z3375⟩,⟨⟨(R u78 Z679 78),(R (R Z5295 u87 87) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1692 65),(R Z6282 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2713 u124 124),(R Z7263 u31 31),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3675⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5470 u42 42) u106 106) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1924,(R Z6618 u47 47),Z1924,Z1924⟩,⟨Z2878,(R Z7464 u110 110),Z2878,Z2878⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4212 u87 87) u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R Z5546 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2003 u47 47),Z6717,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2920 57),(R Z7528 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4499,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1277 121),(R (R Z5768 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u42 42),Z6935,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3175,(R Z7739 u31 31),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z505 15),Z4704,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1470 u31 31),Z6062,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7120,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z5355,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1773,Z6374,Z1773,Z1773⟩,⟨(R u117 Z2739 117),(R Z7365 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4258,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1104 86),(R (R Z5667 u42 42) u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2073,Z6818,Z2073,Z2073⟩,⟨(R u121 Z2940 121),(R Z7640 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4556 u42 42) u106 106),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1330,(R (R Z5784 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2332,Z6982,Z2332,Z2332⟩,⟨(R u128 Z3245 128),(R (R Z7783 u31 31) u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5204 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,Z6126,Z1507,Z1507⟩,⟨Z2623,(R Z7185 u47 47),Z2623,Z2623⟩,Z3566⟩,⟨⟨(R u65 Z845 65),(R (R Z5377 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z6454,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z7428,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4310,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1127 86),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2126 121),Z6858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2999,(R (R Z7682 u47 47) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4576 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1374,Z5855,Z1374,Z1374⟩,⟨Z2428,(R Z7018 u110 110),Z2428,Z2428⟩,⟨Z3325,Z7818,Z3325,Z3325⟩⟩,⟨⟨Z595,(R (R (R Z5270 u42 42) u87 87) u106 106),Z595,Z595⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z6218 u110 110),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2675,Z7236,Z2675,Z2675⟩,Z3617⟩,⟨⟨Z917,(R Z5415 u124 124),Z917,Z917⟩,⟨Z1865,Z6538,Z1865,Z1865⟩,⟨(R u53 Z2817 53),Z7448,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4388,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1205 u22 22),(R (R Z5751 u103 103) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2235,Z6905,Z2235,Z2235⟩,⟨(R u121 Z3041 121),Z7712,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4616,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1401 32),Z5982,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7071,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3412⟩,⟨⟨(R u78 Z684 78),(R Z5303 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1703 65),Z6306,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2717 u124 124),(R Z7280 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3686⟩,⟨⟨(R u4 Z973 4),(R Z5485 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1938,(R Z6638 u110 110),Z1938,Z1938⟩,⟨(R Z2885 u64 64),(R Z7470 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5550 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2034,Z6742,Z2034,Z2034⟩,⟨(R u57 Z2927 57),(R Z7562 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z228,(R (R (R Z4513 u42 42) u103 103) u106 106),Z228,Z228⟩,⟨Z1299,(R (R Z5772 u42 42) u106 106),Z1299,Z1299⟩,⟨(R Z2290 u106 106),(R Z6942 u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3181 u64 64),(R Z7755 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z535,Z4716,Z535,Z535⟩,⟨Z1474,Z6078,Z1474,Z1474⟩,⟨Z2576,(R Z7128 u31 31),Z2576,Z2576⟩,Z3505⟩,⟨⟨Z758,Z5361,Z758,Z758⟩,⟨Z1799,Z6394,Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z7385 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4272 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z5671 u42 42) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2079 u103 103),(R Z6830 u31 31),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2945 121),(R Z7649 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4560 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,(R (R Z5788 u42 42) u106 106),Z1338,Z1338⟩,⟨(R Z2342 u110 110),(R Z6989 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3292 128),(R Z7789 u31 31),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5219 u87 87) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,Z6146,Z1533,Z1533⟩,⟨Z2649,Z7195,Z2649,Z2649⟩,Z3575⟩,⟨⟨Z879,(R (R Z5381 u42 42) u106 106),Z879,Z879⟩,⟨(R u4 Z1837 4),Z6474,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2782 117),Z7432,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4344,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1136,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1136,Z1136⟩,⟨Z2193,Z6864,Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R Z7694 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1384,Z5864,Z1384,Z1384⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7024 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3341,(R Z7830 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R (R Z5274 u42 42) u87 87) u106 106) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1620 32),Z6234,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2681,Z7242,Z2681,Z2681⟩,Z3635⟩,⟨⟨Z940,(R (R (R Z5454 u42 42) u103 103) u106 106),Z940,Z940⟩,⟨(R u53 Z1885 53),Z6562,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),(R Z7454 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4410 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R (R Z5756 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2239,(R Z6913 u110 110),Z2239,Z2239⟩,⟨(R Z3075 u64 64),(R Z7719 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4640 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1413 32),Z6006,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u128 Z2488 128),Z7076,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3418⟩,⟨⟨(R u78 Z692 78),(R Z5312 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1734 u42 42),Z6326,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2723 53),Z7295,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3696⟩,⟨⟨(R u4 Z982 4),Z5504,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1948,(R Z6658 u110 110),Z1948,Z1948⟩,⟨Z2895,(R Z7476 u47 47),Z2895,Z2895⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4237 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),Z5576,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2052,Z6779,Z2052,Z2052⟩,⟨(R u121 Z2931 121),Z7586,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4520 u103 103),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1310,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1310,Z1310⟩,⟨(R (R Z2294 u106 106) u124 124),Z6960,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3211,(R Z7760 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R Z544 u79 79),Z4730,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1495,(R Z6090 u47 47),Z1495,Z1495⟩,⟨Z2601,Z7146,Z2601,Z2601⟩,Z3539⟩,⟨⟨(R u78 Z797 78),(R Z5367 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1815,(R Z6414 u31 31),Z1815,Z1815⟩,⟨(R u117 Z2749 117),Z7400,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4284,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5690 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2083,(R Z6835 u110 110),Z2083,Z2083⟩,⟨(R u57 Z2950 57),(R (R Z7656 u31 31) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4564 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,Z5802,Z1349,Z1349⟩,⟨Z2347,(R Z7003 u31 31),Z2347,Z2347⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7797,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5248 u42 42) u87 87) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6162,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2662,(R Z7199 u47 47),Z2662,Z2662⟩,Z3591⟩,⟨⟨Z892,Z5393,Z892,Z892⟩,⟨(R u68 Z1853 68),(R Z6498 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7437,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4362,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1154 u31 31),(R Z5720 u103 103),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2219,Z6872,Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z7700 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z384,(R (R Z4584 u42 42) u106 106),Z384,Z384⟩,⟨Z1390,Z5923,Z1390,Z1390⟩,⟨(R (R Z2453 u79 79) u103 103),Z7038,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3355,(R Z7838 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z634 78),(R Z5281 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6254,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2698,(R Z7259 u31 31),Z2698,Z2698⟩,Z3644⟩,⟨⟨Z945,(R (R Z5466 u42 42) u106 106),Z945,Z945⟩,⟨(R u117 Z1907 117),Z6602,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R (R Z7458 u31 31) u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4420,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R (R Z5760 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z6923 u31 31),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7727 u47 47) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4650,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1441 u96 96),Z6022,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2498,Z7080,Z2498,Z2498⟩,Z3427⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5319,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1744,(R Z6338 u47 47),Z1744,Z1744⟩,⟨(R u53 Z2728 53),(R Z7304 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3726⟩,⟨⟨(R u4 Z989 4),(R Z5529 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,(R Z6676 u110 110),Z1973,Z1973⟩,⟨(R u128 Z2902 128),(R (R Z7483 u47 47) u110 110),(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4190 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R (R Z5543 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1998 u47 47),(R Z6696 u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2914 57),Z7510,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4476 u42 42) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),Z6932,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7736 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4680,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6050,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7112,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3465⟩,⟨⟨(R u15 Z707 15),Z5339,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1764 u106 106),Z6358,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2736 53),(R Z7350 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4250 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z5664 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2068,(R Z6790 u47 47),Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R Z7624 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4544 u103 103) u124 124),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1325,(R (R Z5781 u42 42) u106 106),Z1325,Z1325⟩,⟨(R Z2319 u47 47),Z6976,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7779 u31 31) u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5199 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,Z6114,Z1500,Z1500⟩,⟨Z2609,(R Z7179 u31 31),Z2609,Z2609⟩,Z3550⟩,⟨⟨(R u1 Z823 1),(R (R Z5374 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),(R Z6434 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z7423,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4302 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1124 86),(R Z5699 u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2121 121),Z6846,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2979 121),(R Z7675 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4573 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1368,Z5839,Z1368,Z1368⟩,⟨(R (R Z2370 u14 14) u42 42),Z7010,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3317,Z7806,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5266 u87 87) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z6194,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2668,(R Z7229 u31 31),Z2668,Z2668⟩,Z3613⟩,⟨⟨(R u86 Z903 86),Z5403,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1862 68),(R Z6520 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z7442,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4382 u42 42) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1191 32),(R (R Z5740 u103 103) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2228,(R Z6898 u47 47),Z2228,Z2228⟩,⟨(R u121 Z3038 121),(R Z7708 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4600,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1395 32),Z5970,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2472,(R Z7050 u47 47),Z2472,Z2472⟩,Z3376⟩,⟨⟨(R u78 Z680 78),(R Z5298 u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1694 65),Z6294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2714 u124 124),(R Z7269 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3680⟩,⟨⟨Z967,(R (R Z5471 u42 42) u106 106),Z967,Z967⟩,⟨Z1928,Z6622,Z1928,Z1928⟩,⟨(R Z2880 u64 64),(R Z7465 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4213 u42 42) u87 87) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z5547 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,Z6719,Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R (R Z7535 u31 31) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4500,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R (R Z5769 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2273,(R Z6937 u31 31),Z2273,Z2273⟩,⟨Z3178,Z7746,Z3178,Z3178⟩⟩,⟨⟨(R u15 Z512 15),Z4706,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1471 u31 31),Z6070,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7123,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5356,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1782,Z6378,Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R (R Z7366 u31 31) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3743⟩⟩,⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨(R u86 Z1105 86),(R (R Z5668 u42 42) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2076,(R Z6820 u31 31),Z2076,Z2076⟩,⟨(R u121 Z2942 121),Z7641,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4557 u42 42) u106 106),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1335,(R (R Z5785 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2334,(R Z6983 u31 31),Z2334,Z2334⟩,⟨(R u128 Z3246 128),(R (R Z7784 u31 31) u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5206 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1513 32),Z6130,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2634,Z7190,Z2634,Z2634⟩,Z3568⟩,⟨⟨(R u65 Z849 65),(R (R Z5378 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z6462,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),Z7429,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4312,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1128 86),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2128 121),(R Z6860 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3000 57),(R Z7688 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4577 u42 42) u106 106) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1375,Z5856,Z1375,Z1375⟩,⟨Z2430,(R Z7019 u47 47),Z2430,Z2430⟩,⟨Z3331,(R Z7820 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z599,(R (R (R Z5271 u42 42) u87 87) u106 106),Z599,Z599⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6222 u47 47),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2677,Z7238,Z2677,Z2677⟩,Z3619⟩,⟨⟨Z926,Z5417,Z926,Z926⟩,⟨Z1871,Z6542,Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z7449 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4396,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1221 86),(R (R Z5753 u42 42) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2236,Z6906,Z2236,Z2236⟩,⟨Z3072,(R Z7714 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z424 65),Z4620,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1404,Z5986,Z1404,Z1404⟩,⟨Z2485,Z7072,Z2485,Z2485⟩,Z3413⟩,⟨⟨(R u78 Z686 78),(R (R Z5304 u87 87) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1706,Z6310,Z1706,Z1706⟩,⟨(R Z2718 u124 124),(R Z7284 u47 47),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3690⟩,⟨⟨(R u4 Z976 4),Z5494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,(R Z6642 u47 47),Z1939,Z1939⟩,⟨(R u128 Z2890 128),(R Z7471 u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4224 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1036 53),Z5562,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2038,(R Z6745 u47 47),Z2038,Z2038⟩,⟨(R u57 Z2928 57),Z7567,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R (R Z4514 u42 42) u103 103) u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1300,(R (R Z5773 u42 42) u106 106),Z1300,Z1300⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6943 u47 47),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3182 u64 64),(R Z7756 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4722 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1476,Z6082,Z1476,Z1476⟩,⟨Z2581,(R Z7134 u47 47),Z2581,Z2581⟩,Z3506⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5362,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1805,Z6402,Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R Z7389 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4274 u42 42) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),Z5675,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2080 u103 103),Z6831,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2946,Z7650,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4561 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,Z5790,Z1339,Z1339⟩,⟨(R Z2344 u110 110),Z6990,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3293 128),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z569,(R (R (R Z5225 u42 42) u87 87) u106 106),Z569,Z569⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6150,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2658,Z7196,Z2658,Z2658⟩,Z3577⟩,⟨⟨(R Z885 u22 22),(R Z5387 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1838 4),(R Z6478 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7434,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4346,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1150 u31 31),(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2198,(R Z6866 u47 47),Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z7695,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4581 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1386,(R Z5866 u124 124),Z1386,Z1386⟩,⟨(R Z2450 u79 79),(R Z7028 u47 47),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3351,(R Z7834 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1623 32),Z6238,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2684,(R Z7245 u47 47),Z2684,Z2684⟩,Z3637⟩,⟨⟨Z941,(R Z5455 u103 103),Z941,Z941⟩,⟨(R u53 Z1888 53),(R Z6570 u31 31),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),(R Z7455 u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4412 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),(R (R Z5757 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,(R Z6914 u47 47),Z2240,Z2240⟩,⟨(R Z3077 u64 64),(R Z7720 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4643,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1418,Z6010,Z1418,Z1418⟩,⟨Z2489,Z7077,Z2489,Z2489⟩,Z3420⟩,⟨⟨(R u78 Z695 78),Z5315,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1735,Z6330,Z1735,Z1735⟩,⟨(R u53 Z2724 53),(R Z7298 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩,⟨⟨(R u4 Z984 4),(R Z5506 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1951,(R Z6662 u47 47),Z1951,Z1951⟩,⟨(R u128 Z2896 128),Z7477,(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4238 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1043 53),(R Z5584 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2053,Z6781,Z2053,Z2053⟩,⟨(R u121 Z2932 121),(R (R Z7601 u31 31) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4532 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1311,(R (R Z5777 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2295,Z6964,Z2295,Z2295⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7763 u47 47) u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4732,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1496,Z6094,Z1496,Z1496⟩,⟨Z2602,(R Z7155 u47 47),Z2602,Z2602⟩,Z3540⟩,⟨⟨(R u78 Z799 78),(R Z5368 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1816 u103 103),Z6418,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2751 117),Z7401,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4290,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1119 86),Z5693,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2095 57),(R Z6836 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R Z7658 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4566 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1363 u31 31),(R Z5820 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2350,(R Z7004 u31 31),Z2350,Z2350⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7800 u47 47),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5254 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1544 86),Z6174,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2663,Z7200,Z2663,Z2663⟩,Z3593⟩,⟨⟨Z894,(R Z5394 u124 124),Z894,Z894⟩,⟨(R u68 Z1854 68),Z6502,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),Z7438,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4364,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1155 u31 31),(R Z5723 u103 103),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2220,Z6876,Z2220,Z2220⟩,⟨(R u57 Z3014 57),(R (R Z7701 u31 31) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z387,(R (R Z4586 u42 42) u106 106),Z387,Z387⟩,⟨Z1391,Z5954,Z1391,Z1391⟩,⟨Z2454,Z7041,Z2454,Z2454⟩,⟨Z3357,(R Z7840 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z635 78),(R Z5288 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6262,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2699,(R Z7260 u31 31),Z2699,Z2699⟩,Z3647⟩,⟨⟨Z952,(R (R Z5467 u42 42) u106 106),Z952,Z952⟩,⟨(R u117 Z1914 117),Z6606,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z7459 u31 31),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4472 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1253 57),(R (R Z5761 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2250,Z6925,Z2250,Z2250⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7728 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4656,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6030,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u128 Z2499 128),Z7084,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3430⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5320,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1760 u106 106),(R Z6340 u47 47),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2729 53),Z7305,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1974 u110 110),(R Z6678 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u128 Z2903 128),(R Z7484 u110 110),(R u128 Z2903 128),(R u128 Z2903 128)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4198 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R (R Z5544 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2000,(R Z6702 u47 47),Z2000,Z2000⟩,⟨(R u57 Z2917 57),(R Z7518 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4484,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1274 121),(R (R Z5766 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2266 u42 42),Z6933,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7737 u31 31) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z493,(R Z4684 u124 124),Z493,Z493⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3467⟩,⟨⟨(R u15 Z710 15),(R Z5352 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z7353 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4252 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z5665 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2070,Z6800,Z2070,Z2070⟩,⟨(R u121 Z2938 121),(R Z7634 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4548 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1326,(R (R Z5782 u42 42) u106 106),Z1326,Z1326⟩,⟨Z2320,(R Z6979 u47 47),Z2320,Z2320⟩,⟨(R u128 Z3243 128),(R Z7780 u31 31),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5201 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1501 32),Z6118,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2611,Z7181,Z2611,Z2611⟩,Z3563⟩,⟨⟨(R u65 Z840 65),(R (R Z5375 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z6442,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),Z7424,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4306,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1125 86),(R Z5706 u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2123 121),(R (R Z6852 u31 31) u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R Z7678 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4574 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1372,Z5843,Z1372,Z1372⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7013 u47 47),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3319,Z7810,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6202,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2671,Z7233,Z2671,Z2671⟩,Z3614⟩,⟨⟨(R u86 Z908 86),Z5404,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1863 68),Z6526,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),(R Z7444 u31 31),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4383 u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1200 32),(R Z5743 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2230,Z6902,Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R Z7709 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4608,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,Z5974,Z1398,Z1398⟩,⟨(R (R Z2477 u47 47) u64 64),Z7068,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3378⟩,⟨⟨(R u78 Z681 78),(R Z5299 u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1698 65),Z6298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2715,(R Z7275 u47 47),Z2715,Z2715⟩,Z3682⟩,⟨⟨(R Z969 u87 87),(R (R Z5472 u42 42) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1935,Z6630,Z1935,Z1935⟩,⟨(R Z2881 u64 64),Z7466,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,Z6725,Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z7540,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4508,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R (R Z5770 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,Z6939,Z2275,Z2275⟩,⟨(R Z3179 u64 64),(R Z7751 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z517,Z4708,Z517,Z517⟩,⟨Z1472,Z6074,Z1472,Z1472⟩,⟨Z2560,(R Z7125 u47 47),Z2560,Z2560⟩,Z3500⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5357,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1787,Z6382,Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R (R Z7367 u31 31) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4268,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2077 u103 103),Z6823,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2943 121),(R Z7643 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4558 u42 42) u106 106),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1336,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1336,Z1336⟩,⟨Z2336,Z6984,Z2336,Z2336⟩,⟨(R u128 Z3247 128),(R (R Z7787 u31 31) u110 110),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5207 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 Z1531 86),Z6138,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2635,Z7191,Z2635,Z2635⟩,Z3572⟩,⟨⟨Z859,(R (R (R Z5379 u42 42) u106 106) u124 124),Z859,Z859⟩,⟨(R u4 Z1834 4),Z6466,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2780 117),(R Z7430 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4328 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1130,Z1130⟩,⟨(R Z2131 u106 106),Z6861,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3001 57),Z7691,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1377,Z5858,Z1377,Z1377⟩,⟨Z2433,Z7020,Z2433,Z2433⟩,⟨Z3337,(R Z7824 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z611 15),(R (R (R Z5272 u42 42) u87 87) u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1617 32),(R Z6224 u47 47),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2679,(R Z7239 u31 31),Z2679,Z2679⟩,Z3620⟩,⟨⟨Z935,(R (R Z5421 u42 42) u106 106),Z935,Z935⟩,⟨(R u53 Z1874 53),Z6550,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),(R Z7450 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4398,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1224 86),(R (R Z5754 u42 42) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2237,(R Z6908 u31 31),Z2237,Z2237⟩,⟨(R Z3073 u64 64),(R Z7715 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4628,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1407 32),Z5998,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u128 Z2486 128),(R Z7073 u31 31),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3415⟩,⟨⟨(R u78 Z689 78),(R Z5308 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z6318,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R (R Z7287 u47 47) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩,⟨⟨(R u4 Z978 4),Z5495,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1941,Z6646,Z1941,Z1941⟩,⟨(R u128 Z2893 128),Z7472,(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4230 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5563 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2040,(R Z6761 u47 47),Z2040,Z2040⟩,⟨(R u57 Z2929 57),Z7576,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4515 u42 42) u103 103) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1302,(R (R Z5774 u42 42) u106 106),Z1302,Z1302⟩,⟨(R (R Z2292 u106 106) u124 124),Z6948,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3183,Z7757,Z3183,Z3183⟩⟩,⟨⟨(R Z541 u79 79),(R Z4724 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1485,(R Z6086 u110 110),Z1485,Z1485⟩,⟨Z2582,(R (R Z7141 u31 31) u110 110),Z2582,Z2582⟩,Z3536⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1813 u103 103),Z6406,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),(R (R Z7392 u47 47) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4276 u42 42) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1116 86),Z5683,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2081 u103 103),Z6833,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2947 57),(R Z7654 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4562 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1340,Z5791,Z1340,Z1340⟩,⟨(R Z2345 u110 110),(R Z6992 u31 31),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u128 Z3298 128),(R (R Z7792 u31 31) u110 110),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5232 u87 87) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1535 86),(R Z6154 u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2660,Z7197,Z2660,Z2660⟩,Z3585⟩,⟨⟨(R Z887 u22 22),Z5388,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1848 68),Z6486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),(R Z7435 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4348,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1151 u31 31),(R (R (R Z5715 u42 42) u103 103) u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2212 u47 47),Z6869,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7698 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4582 u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1388,Z5868,Z1388,Z1388⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7031 u47 47) u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6246,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2693,(R Z7248 u31 31),Z2693,Z2693⟩,Z3641⟩,⟨⟨Z942,(R (R Z5461 u103 103) u124 124),Z942,Z942⟩,⟨(R u117 Z1903 117),(R Z6582 u31 31),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2833 117),(R Z7456 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4414,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6915,Z2241,Z2241⟩,⟨(R Z3078 u64 64),(R Z7723 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z436,Z4644,Z436,Z436⟩,⟨Z1422,(R Z6014 u110 110),Z1422,Z1422⟩,⟨(R u128 Z2490 128),(R Z7078 u110 110),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3422⟩,⟨⟨(R u78 Z699 78),(R Z5316 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1736 u42 42),(R Z6334 u110 110),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2725 53),Z7300,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩,⟨⟨(R u4 Z986 4),(R (R Z5522 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1971 u110 110),Z6666,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u128 Z2899 128),(R Z7480 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4239 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5586,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2055,Z6782,Z2055,Z2055⟩,⟨(R u121 Z2933 121),(R Z7615 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4536 u103 103),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1312,(R (R Z5778 u42 42) u106 106),Z1312,Z1312⟩,⟨Z2302,Z6965,Z2302,Z2302⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7764 u110 110),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z546,(R Z5193 u87 87),Z546,Z546⟩,⟨Z1497,Z6102,Z1497,Z1497⟩,⟨Z2606,(R Z7160 u47 47),Z2606,Z2606⟩,Z3543⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5369 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1817 u103 103),Z6422,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2752 117),(R Z7407 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3775⟩⟩,⟨⟨⟨Z88,Z4296,Z88,Z88⟩,⟨(R u86 Z1121 86),Z5694,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2099 57),Z6837,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2953 57),(R Z7670 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4568 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1364 u31 31),(R Z5829 u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2351,(R (R Z7005 u31 31) u110 110),Z2351,Z2351⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7801,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1545 78),Z6178,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2665,Z7216,Z2665,Z2665⟩,Z3594⟩,⟨⟨(R u86 Z895 86),Z5395,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1857 68),Z6510,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7439,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4368,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z5729 u103 103) u124 124),Z1182,Z1182⟩,⟨Z2222,(R (R Z6878 u47 47) u110 110),Z2222,Z2222⟩,⟨(R u57 Z3015 57),(R (R Z7702 u31 31) u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4588 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5958,Z1392,Z1392⟩,⟨Z2465,Z7042,Z2465,Z2465⟩,⟨Z3359,(R (R Z7843 u47 47) u110 110),Z3359,Z3359⟩⟩,⟨⟨Z644,(R (R Z5289 u87 87) u124 124),Z644,Z644⟩,⟨(R u1 Z1663 1),Z6270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2704,(R (R Z7261 u31 31) u110 110),Z2704,Z2704⟩,Z3649⟩,⟨⟨Z958,(R (R Z5468 u42 42) u106 106),Z958,Z958⟩,⟨(R u117 Z1917 117),Z6610,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2859,Z7461,Z2859,Z2859⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4473 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1265 121),(R (R Z5762 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R Z6928 u110 110),Z2252,Z2252⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7730 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4666,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6034,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u128 Z2500 128),Z7087,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3434⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5325,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1761,Z6342,Z1761,Z1761⟩,⟨(R u53 Z2731 53),(R Z7334 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩,⟨⟨(R u68 Z999 68),(R (R Z5539 u103 103) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1975 u110 110),Z6682,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2904,(R Z7486 u47 47),Z2904,Z2904⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30323 ok30323)
