import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 882808890990297108) (lf 90117)) (node (lf 810740302977712260) (lf 6040240158) (lf 104466222465062) (lf 810740302977712260)) (node (lf 1695823) (lf 1144031961552699468) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1152999579327774732) (lf 17114718415) (lf 17114718415))) (node (node (lf 1646737) (lf 9060433964) (lf 7674638250666331865110) (lf 1646737)) (node (lf 97318524510351) (lf 5100716076) (lf 1044939579503476792) (lf 97318524510351)) (node (lf 1777861) (lf 1022407284896333838) (lf 1777861) (lf 1777861)) (node (lf 17181638840) (lf 7674674273965792755724) (lf 17181638840) (lf 17181638840))) (node (node (lf 1812111379) (lf 126452763508790) (lf 936852086921494554) (lf 1812111379)) (node (lf 846777897163571348) (lf 9371783754641110941742) (lf 1153043564893814872) (lf 846777897163571348)) (node (lf 17047478486) (lf 1022424878290599968) (lf 17047478486) (lf 17047478486)) (node (lf 3162395) (lf 6789122473134578204686) (lf 3162395) (lf 3162395))) (node (node (lf 50031738707987) (lf 1144031962022789206) (lf 7969876233336327274528) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 8322121782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 140754334187576) (lf 15638257865) (lf 15638257865)) (node (lf 3490125) (lf 1153049057485979662) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 98964972404766) (lf 7969930269934786052116) (lf 1138823)) (node (lf 1035923583082487942) (lf 117653516156958) (lf 8560262118987189125158) (lf 1035923583082487942)) (node (lf 131405666967695) (lf 1035941172315209806) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347177) (lf 5682272791614206427148) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624369291) (lf 95666571755566) (lf 882809990636142614) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1144016568389681196) (lf 118760008024152) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 1130491477332590612) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884832141422) (lf 8191291194421656813580) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10182836929063844724740) (lf 1026922978548154426) (lf 6125057710773940551712) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 98962086740020) (lf 12416622761) (lf 12416622761)) (node (lf 1876195) (lf 1022418281489170468) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 6494001589552452780046) (lf 3391789) (lf 3391789))) (node (node (lf 1548443) (lf 1144039658604183652) (lf 6789149506826970382372) (lf 1548443)) (node (lf 118211393151171) (lf 1035953265466703926) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 138003206357080) (lf 811083) (lf 811083)) (node (lf 3359067) (lf 6125012668180596998164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1220741) (lf 125353251864606) (lf 7674539171474529533974) (lf 1220741)) (node (lf 15637749927) (lf 126450683035678) (lf 999902483181191216) (lf 15637749927)) (node (lf 62127843434573) (lf 1144046255204073562) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 1153006176397639692) (lf 958563) (lf 958563))) (node (node (lf 96216999387275) (lf 95666438111278) (lf 8560262110191096102934) (lf 96216999387275)) (node (lf 131953275027624) (lf 1144031961552699436) (lf 1044957171957956702) (lf 131953275027624)) (node (lf 14564384921) (lf 1022405086409916438) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 7674512145478718750734) (lf 3227907) (lf 3227907))) (node (node (lf 118207768879251) (lf 125353386082380) (lf 8560036935707285307424) (lf 118207768879251)) (node (lf 105015911211163) (lf 8855364995867386429492) (lf 105015911211163) (lf 105015911211163)) (node (lf 8707908163813707907236) (lf 1130512369261789222) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522871) (lf 7674674275065304383502) (lf 3522871) (lf 3522871))) (node (node (lf 52229017165847) (lf 102258474057758) (lf 1153022670682914852) (lf 52229017165847)) (node (lf 7047028805) (lf 102262903504954) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 1022439174492110918) (lf 1663147) (lf 1663147)) (node (lf 3359079) (lf 7231844334202947633172) (lf 3359079) (lf 3359079)))) (node (node (node (lf 598033) (lf 98964972404780) (lf 6789140491931134230550) (lf 598033)) (node (lf 12550758563) (lf 95662612267052) (lf 7969930285327948841008) (lf 12550758563)) (node (lf 1080978823360086160) (lf 1022408384273760268) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 137454121795762) (lf 7969732107153134878732) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 3288604689) (lf 1080962874132037637) (lf 6494001596149522546714) (lf 3288604689)) (node (lf 12148170899) (lf 8855247898978539700270) (lf 1153035866970128452) (lf 12148170899)) (node (lf 8523604047) (lf 1022431474957811738) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 8191029986742780477454) (lf 3293453) (lf 3293453))) (node (node (lf 5973155865) (lf 1035941173053407310) (lf 8191183119025716002848) (lf 5973155865)) (node (lf 175925618933792) (lf 1080962874937835572) (lf 175925618933792) (lf 175925618933792)) (node (lf 1071983720075411622) (lf 1130525564072607792) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3547567) (lf 140750240202766) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 95663551791134) (lf 8560262117887677497380) (lf 2617548835)) (node (lf 5302231115) (lf 1144016568389943354) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 1044959923018727518) (lf 8523751535) (lf 8523751535)) (node (lf 3457393) (lf 1153012774004375572) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 1044938477575929876) (lf 548871)) (node (lf 1026919682362613892) (lf 8321941534) (lf 140750106181670) (lf 1026919682362613892)) (node (lf 52232104534087) (lf 125352647884876) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129722695729) (lf 6051198665889813790732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7379454317793767374980) (lf 126452763508780) (lf 1153018271696814102) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 125351036895276) (lf 7674737348549831868472) (lf 131404458762415)) (node (lf 1761367) (lf 1022418280012775438) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 936852085981970444) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 8926494774) (lf 972881983452151834) (lf 10134659219)) (node (lf 31339772698647) (lf 1080959575597350958) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376071201) (lf 1022431475360464928) (lf 6376071201) (lf 6376071201)) (node (lf 3408159) (lf 7305631307199385174030) (lf 3408159) (lf 3408159))) (node (node (lf 10404369013426299748362) (lf 126452897726554) (lf 7969885240535582031904) (lf 10404369013426299748362)) (node (lf 15369543875) (lf 1080977167783411766) (lf 15369543875) (lf 15369543875)) (node (lf 132506789388457) (lf 124808529936464) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178833) (lf 6124994653782087483412) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 102258473943045) (lf 8560262109091584475156) (lf 1204363)) (node (lf 3288670247) (lf 139646433067038) (lf 855785096081768496) (lf 3288670247)) (node (lf 131406606491847) (lf 1144031961552732246) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507057660081) (lf 6789077436038792790028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887797105876965343236) (lf 927837189676056622) (lf 140750240268310) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 125351037075500) (lf 936856487249707076) (lf 62125695688749)) (node (lf 999917878962176198) (lf 124807187431444) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 141304358887647) (lf 8560262104693537964044) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1220755) (lf 1080966172666970117) (lf 7305649331493499338784) (lf 1220755)) (node (lf 1414197357163462698) (lf 7896044232040197341236) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1876069) (lf 1022431475628900388) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 6789194530728616263694) (lf 3359023) (lf 3359023))) (node (node (lf 12684894349) (lf 126452763689062) (lf 8560036937906308562980) (lf 12684894349)) (node (lf 7896134315035445444742) (lf 1080990361923141686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 17181925566) (lf 1958125) (lf 1958125)) (node (lf 3490139) (lf 855768601528057876) (lf 3490139) (lf 3490139)))) (node (node (node (lf 122887) (lf 131950321729566) (lf 6125039690877872898070) (lf 122887)) (node (lf 12416589993) (lf 1035953265466703902) (lf 891817191635730480) (lf 12416589993)) (node (lf 62127843418185) (lf 9372026978707803340900) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 6789122472035066576908) (lf 974931) (lf 974931))) (node (node (lf 927820697673220230) (lf 98964972421172) (lf 6125039693076896153626) (lf 927820697673220230)) (node (lf 131953274978448) (lf 8322236460) (lf 936857586895552582) (lf 131953274978448)) (node (lf 12765696389844703002650) (lf 124807187447830) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 1153002877996924942) (lf 3547567) (lf 3547567))) (node (node (lf 117657945956486) (lf 131948912148487) (lf 855780696961450016) (lf 117657945956486)) (node (lf 9224227824150619963546) (lf 963869284625989684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731273252903) (lf 1130525563401519142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 1153022669206519822) (lf 3359035) (lf 3359035))) (node (node (lf 52228882915343) (lf 6040158238) (lf 1044938478649671716) (lf 52228882915343)) (node (lf 13490512069) (lf 8855364999165921312826) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 1022435876628267088) (lf 8389533805) (lf 8389533805)) (node (lf 3506535) (lf 8191075026037589147668) (lf 3506535) (lf 3506535)))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337260) (lf 8191093041535610290198) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1026916379263352876) (lf 8191327243009885143088) (lf 26941055082509)) (node (lf 5839151171) (lf 1022424876948422668) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 8560036924712169029644) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715087) (lf 98965107212340) (lf 846773497304055834) (lf 10805715087)) (node (lf 1482805) (lf 95662612332590) (lf 8560226107782356140102) (lf 1482805)) (node (lf 69825364451415) (lf 1044959918455324698) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 6125012664882062114830) (lf 3244303) (lf 3244303))) (node (node (lf 14563877015) (lf 113258758373454) (lf 936852087324147744) (lf 14563877015)) (node (lf 175925618933792) (lf 927843783054671926) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273498665) (lf 140754334122032) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227973) (lf 7674737325460087685134) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 837768490630152222) (lf 846773498109362214) (lf 11476983971)) (node (lf 6107553867) (lf 8855473085556978401338) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 140753059471464) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 7231916391796985692180) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 1044939577087557652) (lf 286739)) (node (lf 88858040197222780681601030) (lf 963872580610506782) (lf 140750240399398) (lf 88858040197222780681601030)) (node (lf 100949364644899552838074382) (lf 139646433460300) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510795824) (lf 855765302456254476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812062219) (lf 8926494764) (lf 8191183113528157863958) (lf 1812062219)) (node (lf 105015105904783) (lf 139646432886828) (lf 8560226100085774745656) (lf 105015105904783)) (node (lf 52232641372183) (lf 1022425976594284558) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 936853185493598220) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 139646432886791) (lf 7674728324857902694426) (lf 12013723795)) (node (lf 11437512781245968597014) (lf 963865983809404974) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1585318751787155488) (lf 1022439171941974048) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3195173) (lf 8560009904213916385294) (lf 3195173) (lf 3195173))) (node (node (lf 10805797005) (lf 9060712538) (lf 8191291205416773091360) (lf 10805797005)) (node (lf 56630151012419) (lf 1080981565829988406) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175145129) (lf 138003608993886) (lf 16175145129) (lf 16175145129)) (node (lf 3342673) (lf 855766402504769556) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 8926101534) (lf 1153049057888632852) (lf 1597587)) (node (lf 3825541157) (lf 1035941170838618142) (lf 8191183127821809025072) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 1080981566635507798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419117745) (lf 8191029985643268849676) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 79174300680324) (lf 95666437832750) (lf 1153029266813255702) (lf 79174300680324)) (node (lf 3288702993) (lf 113255738097708) (lf 140750777450566) (lf 3288702993)) (node (lf 999917328870719638) (lf 1130517865612050452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153061709118554334) (lf 5534689832924518449166) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1482901) (lf 102263642095674) (lf 8560027928508030550048) (lf 1482901)) (node (lf 11585104749883086422042) (lf 927840484519936052) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280612) (lf 140752723410980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522863) (lf 7305703364793423233038) (lf 3522863) (lf 3522863))) (node (node (lf 1220749) (lf 131950321827952) (lf 7305703376888051138596) (lf 1220749)) (node (lf 8486466157489704943750) (lf 1144046255204073526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 1022435875822960708) (lf 1941675) (lf 1941675)) (node (lf 3408225) (lf 8559982885914686996500) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1171591) (lf 8926494750) (lf 855771900197208086) (lf 1171591)) (node (lf 1400875) (lf 126452159528990) (lf 1044939578966605872) (lf 1400875)) (node (lf 7583965201) (lf 1144040757646032998) (lf 7583965201) (lf 7583965201)) (node (lf 679987) (lf 7674566187574735667212) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 963869285229969460) (lf 855771900465643546) (lf 1187857)) (node (lf 3557187619) (lf 125352647884844) (lf 1044949475510779984) (lf 3557187619)) (node (lf 1826911) (lf 1022435872735952918) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 6124994650483552600078) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 8322121735) (lf 8191147090228696973344) (lf 2214797335)) (node (lf 12685099188) (lf 1080962874132348980) (lf 12685099188) (lf 12685099188)) (node (lf 131407277777095) (lf 103365904982064) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 972880883135217678) (lf 3506491) (lf 3506491))) (node (node (lf 10551960966121102950414) (lf 8321859614) (lf 1153029267752779812) (lf 10551960966121102950414)) (node (lf 14027399365) (lf 8486466146488078221370) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 1044959922079203408) (lf 7315693645) (lf 7315693645)) (node (lf 3309929) (lf 6789140490831622602772) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1384583) (lf 5100634119) (lf 6789149499130388987926) (lf 1384583)) (node (lf 11068532857727317475340) (lf 98959670804524) (lf 1153049059767681072) (lf 11068532857727317475340)) (node (lf 1761491) (lf 1022435872064864268) (lf 1761491) (lf 1761491)) (node (lf 7986798647) (lf 7231916387398939181068) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 102263507337270) (lf 8191147086930162090010) (lf 11879456909)) (node (lf 103916265447603) (lf 1080959575597170734) (lf 1153043563685855302) (lf 103916265447603)) (node (lf 69825364451359) (lf 1022408385615937568) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227925) (lf 855768601125404686) (lf 3227925) (lf 3227925))) (node (node (lf 14563942553) (lf 117656804606038) (lf 140750106132512) (lf 14563942553)) (node (lf 13356277955) (lf 1080966172666970166) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960349040712) (lf 1022424879901212728) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162439) (lf 7969930266636251168782) (lf 3162439) (lf 3162439))) (node (node (lf 55528357437477) (lf 98962086723614) (lf 8191147093527231856678) (lf 55528357437477)) (node (lf 13893198019) (lf 9372026955618059157562) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 6493893502061884063756) (lf 7449731119) (lf 7449731119)) (node (lf 3252619) (lf 8560081965106489327636) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 8925839390) (lf 1153029266679037972) (lf 1138821)) (node (lf 127005338427555) (lf 1080966172666970142) (lf 1153030367398641702) (lf 127005338427555)) (node (lf 122609573945543) (lf 113258019897422) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507192074449) (lf 7969660049559096819724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403045515) (lf 139646432804871) (lf 936852086653059094) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1026922976333217836) (lf 1153043562746331192) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 140752723230734) (lf 119311441748119) (lf 119311441748119)) (node (lf 208915598884972) (lf 7674737324360576057356) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7748434236364146507923) (lf 963872580610506757) (lf 8560262112390119358490) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 9371972905825460846638) (lf 31339772813353) (lf 31339772813353)) (node (lf 193519952724000) (lf 140752723378208) (lf 193519952724000) (lf 193519952724000)) (node (lf 3162407) (lf 7674584203072756809742) (lf 3162407) (lf 3162407))) (node (node (lf 12684845205) (lf 1035953267681312868) (lf 1153040262600785952) (lf 12684845205)) (node (lf 98531217821732469624815622) (lf 126450683035702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 17181925564) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 8191029990041315360788) (lf 3178841) (lf 3178841)))) (node (node (node (lf 172037) (lf 117656670355486) (lf 6789095455934860443670) (lf 172037)) (node (lf 7046897705) (lf 117653784674334) (lf 882808892869345328) (lf 7046897705)) (node (lf 8781650092566125265038) (lf 1144039658134208602) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107209818288) (lf 6125012663782550487052) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 81604190059559036492267526) (lf 1035923580733145134) (lf 8191291199919214952470) (lf 81604190059559036492267526)) (node (lf 91882494582086001678942224) (lf 117653784674348) (lf 140751448539216) (lf 91882494582086001678942224)) (node (lf 1549287205854838808) (lf 1044959918052671508) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1148555359906676926) (lf 6789068429939049660430) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 47832447049751) (lf 117656804573260) (lf 855775199403229216) (lf 47832447049751)) (node (lf 103916399648939) (lf 1080962874132234292) (lf 103916399648939) (lf 103916399648939)) (node (lf 128108474179749) (lf 124807187578918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 8560081961807954444302) (lf 3522869) (lf 3522869))) (node (node (lf 18144022454295) (lf 139646903238780) (lf 855785095276462116) (lf 18144022454295)) (node (lf 5973286983) (lf 102260621803578) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 140752723673156) (lf 1958059) (lf 1958059)) (node (lf 3514795) (lf 6493974571253223391252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 139647037456414) (lf 7969714098252183502870) (lf 139271)) (node (lf 3959775267) (lf 139646433460254) (lf 8560172052492199690288) (lf 3959775267)) (node (lf 131955422773448) (lf 1022398488668962828) (lf 131955422773448) (lf 131955422773448)) (node (lf 2056371) (lf 1153009474932572172) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 1026919677798285319) (lf 8560009910810986151962) (lf 5435957263)) (node (lf 3959840803) (lf 1144040757645852716) (lf 7674737355146901635140) (lf 3959840803)) (node (lf 6376087583) (lf 1022408385213284378) (lf 6376087583) (lf 6376087583)) (node (lf 3178765) (lf 855766402102116366) (lf 3178765) (lf 3178765))) (node (node (lf 3825410069) (lf 963883579015348302) (lf 855785095008026656) (lf 3825410069)) (node (lf 17047216314) (lf 1026919679409291316) (lf 17047216314) (lf 17047216314)) (node (lf 1071984270166999238) (lf 1022424879364341808) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3408193) (lf 882809990099271694) (lf 3408193) (lf 3408193))) (node (node (lf 270361) (lf 837765192095219742) (lf 7969930278730879074340) (lf 270361)) (node (lf 15638077641) (lf 1026922976333479994) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 1022439175700070488) (lf 7315497005) (lf 7315497005)) (node (lf 3506539) (lf 8560027921910960783380) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1384581) (lf 117656804573228) (lf 846773497035620374) (lf 1384581)) (node (lf 11142328842871013457958) (lf 1026919677798285356) (lf 1044938479991849016) (lf 11142328842871013457958)) (node (lf 14430134419) (lf 140752723214348) (lf 14430134419) (lf 14430134419)) (node (lf 17248755897) (lf 8560081960708442816524) (lf 17248755897) (lf 17248755897))) (node (node (lf 14027202705) (lf 117656670355510) (lf 8191183115727181119514) (lf 14027202705)) (node (lf 103916265447589) (lf 7896044228741662457902) (lf 1153040265822011472) (lf 103916265447589)) (node (lf 69825364353055) (lf 124807187529760) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162391) (lf 1153006176531857422) (lf 3162391) (lf 3162391))) (node (node (lf 50029859659795) (lf 1080981567239487574) (lf 1044939577892864032) (lf 50029859659795)) (node (lf 8338874188302428700867) (lf 6040420406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 1022439173552586808) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375437) (lf 8560262105793049591822) (lf 3375437) (lf 3375437))) (node (node (lf 88255274414891845003001860) (lf 102258474139678) (lf 7231952430489609371686) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 117653784674380) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 7674485122781442850828) (lf 16175194287) (lf 16175194287)) (node (lf 3375485) (lf 7674674278363839266836) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 936852086518841364) (lf 90119)) (node (lf 1026913085091496068) (lf 125351036895262) (lf 936852087726800934) (lf 1026913085091496068)) (node (lf 52232238784583) (lf 131948912263244) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718383) (lf 5534689831825006821388) (lf 17114718383) (lf 17114718383))) (node (node (lf 1384601) (lf 125353251864620) (lf 7969786155846221561878) (lf 1384601)) (node (lf 105015240155303) (lf 113254932594732) (lf 140750240546872) (lf 105015240155303)) (node (lf 1777813) (lf 1022408384407977998) (lf 1777813) (lf 1777813)) (node (lf 15571026104) (lf 8560117989505461846028) (lf 15571026104) (lf 15571026104))) (node (node (lf 3422724115) (lf 126452897726518) (lf 999902481704796186) (lf 3422724115)) (node (lf 828761849185206420) (lf 927837185985052718) (lf 1153049062854688862) (lf 828761849185206420)) (node (lf 17047478478) (lf 1130511269347491872) (lf 17047478478) (lf 17047478478)) (node (lf 3244315) (lf 846764700405596174) (lf 3244315) (lf 3244315))) (node (node (lf 50031738707979) (lf 1144031962157006934) (lf 8191237162221244547104) (lf 50031738707979)) (node (lf 11953940559313576148996) (lf 139646433067062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257833) (lf 15235268796) (lf 15638257833) (lf 15638257833)) (node (lf 3359055) (lf 5682272796012252938260) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204359) (lf 98965106622494) (lf 8191291198819703324692) (lf 1204359)) (node (lf 1035923583015338118) (lf 125351037075486) (lf 1153043561538371622) (lf 1035923583015338118)) (node (lf 122609439695047) (lf 1080977168588996686) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057856721) (lf 5903633720499123699724) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7453250302387237781643) (lf 837765197128482862) (lf 936853186164686870) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 113254932774956) (lf 122058542907486) (lf 8781505959233624260750)) (node (lf 122609976631447) (lf 1022408384810631188) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884832141406) (lf 8560226075896518934540) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1243022085866012676) (lf 1026922978682372154) (lf 6493992592248802672672) (lf 1243022085866012676)) (node (lf 12416622745) (lf 98964368441396) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 124807187562532) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 7674593210272011567118) (lf 3440941) (lf 3440941))) (node (node (lf 10805747853) (lf 1144039658738401380) (lf 855775199671664676) (lf 10805747853)) (node (lf 127007486173379) (lf 1080989262411497526) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 138003609010270) (lf 811051) (lf 811051)) (node (lf 3391835) (lf 6493947549655459119124) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1351813) (lf 125353386082334) (lf 8559982887014198624278) (lf 1351813)) (node (lf 11879653541) (lf 131948912263198) (lf 1044938479454978096) (lf 11879653541)) (node (lf 62127843434569) (lf 139646433460314) (lf 62127843434569) (lf 62127843434569)) (node (lf 958547) (lf 6051252709085342334988) (lf 958547) (lf 958547))) (node (node (lf 113811198713999) (lf 95666572329006) (lf 1153040261929697302) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 125351037190188) (lf 140752388063326) (lf 1080961229026295952)) (node (lf 1777865) (lf 1130491477466808342) (lf 1777865) (lf 1777865)) (node (lf 3260675) (lf 7969660050658608447502) (lf 3260675) (lf 3260675))) (node (node (lf 83573018345606) (lf 126452897726540) (lf 1153012774809681952) (lf 83573018345606)) (node (lf 102816351084699) (lf 927840487606960180) (lf 102816351084699) (lf 102816351084699)) (node (lf 1044961022799544484) (lf 1022431475763118118) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178809) (lf 7969822180245194080270) (lf 3178809) (lf 3178809))) (node (node (lf 52229017165839) (lf 5100634142) (lf 104466222448676) (lf 52229017165839)) (node (lf 5973352521) (lf 1144016568389828666) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 1130525565549002822) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408231) (lf 7305631310497920057364) (lf 3408231) (lf 3408231)))) (node (node (node (lf 335897) (lf 8925921324) (lf 846766899965755414) (lf 335897)) (node (lf 12550758539) (lf 927837185984806956) (lf 8191291214212866113584) (lf 12550758539)) (node (lf 131955422724240) (lf 1022413881831981068) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566565) (lf 8560027917512914272268) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436088337) (lf 1080962875541815348) (lf 8560036932408750424090) (lf 5436088337)) (node (lf 12550824099) (lf 810743598760230958) (lf 8191327254005001420868) (lf 12550824099)) (node (lf 6375989279) (lf 1022435873004388378) (lf 6375989279) (lf 6375989279)) (node (lf 3326221) (lf 8559964868217642598414) (lf 3326221) (lf 3326221))) (node (node (lf 10268893333) (lf 1080977169192976462) (lf 8560118000500578123808) (lf 10268893333)) (node (lf 21475295280) (lf 9372026952319524274228) (lf 21475295280) (lf 21475295280)) (node (lf 1908841) (lf 1044959919931719728) (lf 1908841) (lf 1908841)) (node (lf 3424579) (lf 7674728318260832927758) (lf 3424579) (lf 3424579))) (node (node (lf 11208532131) (lf 1080959575597105182) (lf 1153040262869221412) (lf 11208532131)) (node (lf 5167996995) (lf 8486529196882861523002) (lf 5167996995) (lf 5167996995)) (node (lf 7584211023) (lf 1130531064717836382) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 6789194534027151147028) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 140750106034196) (lf 155659)) (node (lf 1368103) (lf 139646432886814) (lf 882809991709884454) (lf 1368103)) (node (lf 52232104501263) (lf 126452159529036) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1138699) (lf 131950321729580) (lf 855785094336938006) (lf 1138699)) (node (lf 131403519221903) (lf 126450682740780) (lf 1153030368606601272) (lf 131403519221903)) (node (lf 52232775721031) (lf 124807187382286) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 999902480765272076) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 9060712502) (lf 999903581216423962) (lf 12013707411)) (node (lf 30239992635415) (lf 7896134300734210031662) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376005665) (lf 1130517866417356832) (lf 6376005665) (lf 6376005665)) (node (lf 3490079) (lf 7674566188674247294990) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 131950321729626) (lf 8560181050895361425440) (lf 12550627475)) (node (lf 15369576645) (lf 113258019799094) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 138002669469776) (lf 15638241481) (lf 15638241481)) (node (lf 3211601) (lf 6493929535256949604372) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 102263507337246) (lf 1153040261795479572) (lf 1335435)) (node (lf 3825541159) (lf 963883575726948382) (lf 7231952435987167510576) (lf 3825541159)) (node (lf 122609439662223) (lf 8486529212276024311894) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419314385) (lf 855766401967898636) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 81000834017446539126980612) (lf 927837185984806919) (lf 7674728322658879438870) (lf 81000834017446539126980612)) (node (lf 3288719401) (lf 131948912148524) (lf 1044942878306795588) (lf 3288719401)) (node (lf 999917878962176150) (lf 1022424877485293588) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141304358887615) (lf 1153040261258608652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12147925139) (lf 1080966174076698682) (lf 7674584212968361459744) (lf 12147925139)) (node (lf 1414197357163462682) (lf 837768492777685044) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 57731139018789) (lf 1022435873675477028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408175) (lf 846773496498749454) (lf 3408175) (lf 3408175))) (node (node (lf 1319053) (lf 126452897906790) (lf 1153012775078117412) (lf 1319053)) (node (lf 8486430125394151096454) (lf 126452159529014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022425980218163268) (lf 1941731) (lf 1941731)) (node (lf 3539291) (lf 7231817312605183361044) (lf 3539291) (lf 3539291)))) (node (node (node (lf 188423) (lf 131948911771655) (lf 6493974572352735019030) (lf 188423)) (node (lf 15637815465) (lf 125352647884830) (lf 936853187909517360) (lf 15637815465)) (node (lf 7583965261) (lf 1144039658134405220) (lf 7583965261) (lf 7583965261)) (node (lf 974899) (lf 846764700271378444) (lf 974899) (lf 974899))) (node (node (lf 7600842263877932630150) (lf 98965106638900) (lf 6493974574551758274586) (lf 7600842263877932630150)) (node (lf 1466419) (lf 139646433181740) (lf 999907981678854214) (lf 1466419)) (node (lf 12765696389844702937114) (lf 1022424877619511318) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 5682272792713718054926) (lf 3383707) (lf 3383707))) (node (node (lf 117657878806662) (lf 131950455947340) (lf 7231916398394055458848) (lf 117657878806662)) (node (lf 9224218816401005428890) (lf 9371909858729212428340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798918) (lf 1044959919260631078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 104466222268430) (lf 3391803) (lf 3391803))) (node (node (lf 52228882882575) (lf 125351036813342) (lf 140750106165284) (lf 52228882882575)) (node (lf 14027399367) (lf 927843786141843514) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 1130522267685158992) (lf 7584194637) (lf 7584194637)) (node (lf 3539303) (lf 8560009907512451268628) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1106053) (lf 102258474057735) (lf 8560027923010472411158) (lf 1106053)) (node (lf 59926403915789) (lf 1035923578652311596) (lf 8560262124484747264048) (lf 59926403915789)) (node (lf 5839151123) (lf 1022425976460066828) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 6789194529629104635916) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456911) (lf 1144013269854748677) (lf 855780696558796826) (lf 11879456911)) (node (lf 31339638464533) (lf 963865983540707374) (lf 1153035867104346182) (lf 31339638464533)) (node (lf 52232909938719) (lf 140752723329050) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260687) (lf 6493947546356924235790) (lf 3260687) (lf 3260687))) (node (node (lf 10805780629) (lf 1144027563506122757) (lf 972880884343177248) (lf 10805780629)) (node (lf 1597507) (lf 963872580610506806) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 124807187726392) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260741) (lf 7969885230639977381902) (lf 3260741) (lf 3260741))) (node (node (lf 12013854883) (lf 98961147199518) (lf 7305703377987562766374) (lf 12013854883)) (node (lf 5302214667) (lf 1035930177198932026) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 5534662810227242549260) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 7674638249566820237332) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 140750240251924) (lf 548883)) (node (lf 88859811084653856798556166) (lf 102260621656094) (lf 1153029267886997542) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 963883575995449422) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488242360368) (lf 7231790286609372577804) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9597722763) (lf 9060712492) (lf 8560117995003019984918) (lf 9597722763)) (node (lf 105015105872015) (lf 102259682132012) (lf 1153035866164822072) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 1022431474152505358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 1044939576550686732) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161207443) (lf 139647037456438) (lf 1153029267081691162) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 8855401021365870575662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520355442720) (lf 1130525562998865952) (lf 193520355442720) (lf 193520355442720)) (node (lf 3227941) (lf 1153009475066789902) (lf 3227941) (lf 3227941))) (node (node (lf 12684894363) (lf 139646903238746) (lf 8560226086891635212320) (lf 12684894363)) (node (lf 56630687948871) (lf 117656066375734) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 127558584074344) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408215) (lf 7231799298206673846292) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597603) (lf 5100519431) (lf 5903651740395191353366) (lf 1597603)) (node (lf 7046766629) (lf 1080977167783411742) (lf 8560118009296671146032) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 1144031961553010774) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014928) (lf 8559964867118130970636) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1171471) (lf 95666572050478) (lf 7674737329858134196246) (lf 1171471)) (node (lf 7583703085) (lf 1026933971449659436) (lf 972891881338503248) (lf 7583703085)) (node (lf 1777753) (lf 1022435872601735188) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554302) (lf 5682263785514463297550) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1237015) (lf 1144016568860000314) (lf 1153011675298037792) (lf 1237015)) (node (lf 105016045559987) (lf 963869282075770932) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076771388835266596) (lf 140754334023716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 7674638246268285353998) (lf 3309873) (lf 3309873))) (node (node (lf 1548437) (lf 131950456045680) (lf 7674638258362913259556) (lf 1548437)) (node (lf 1646665) (lf 139646433460278) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1022439174357893188) (lf 1958115) (lf 1958115)) (node (lf 3440993) (lf 1153006176934510612) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 8321744903) (lf 7231844335302459260950) (lf 1237127)) (node (lf 3154485291) (lf 1144040757645852702) (lf 140750240481328) (lf 3154485291)) (node (lf 101553901283135817486237712) (lf 1144046255204171888) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 7969714092754625363980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 98964972716084) (lf 7305631313796454940698) (lf 1140973581)) (node (lf 3557187603) (lf 1144039658134208556) (lf 140751448555600) (lf 3557187603)) (node (lf 6376087639) (lf 1022439171270885398) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 6493929531958414721038) (lf 3260681) (lf 3260681))) (node (node (lf 3825410071) (lf 9060712524) (lf 8560081971703559094304) (lf 3825410071)) (node (lf 140200551866543) (lf 98964368736308) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 124807187660848) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 999902480899489806) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 139646432804894) (lf 7674737337554715590692) (lf 1318945)) (node (lf 14564270277) (lf 8855401027962940342330) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 1130531063778312272) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7231862348601457147924) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646727) (lf 9060319276) (lf 8191102048734865047574) (lf 1646727)) (node (lf 1433647) (lf 98961147199532) (lf 104466222612536) (lf 1433647)) (node (lf 1728707) (lf 1022439170599796748) (lf 1728707) (lf 1728707)) (node (lf 7986667575) (lf 7305703363693911605260) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 102263641554998) (lf 8560081968405024210970) (lf 14026940557)) (node (lf 101716973740197) (lf 95665833558062) (lf 1153049061244076102) (lf 101716973740197)) (node (lf 69825364418639) (lf 1022413883174158368) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277077) (lf 7305604285601620901902) (lf 3277077) (lf 3277077))) (node (node (lf 14564139161) (lf 1026938371845161046) (lf 882809991307231264) (lf 14564139161)) (node (lf 13624713411) (lf 102262903357494) (lf 13624713411) (lf 13624713411)) (node (lf 13282128667113555558440) (lf 1022425979412856888) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211591) (lf 8560226076996030562318) (lf 3211591) (lf 3211591))) (node (node (lf 55528894341157) (lf 1080962874132037662) (lf 8560081975002093977638) (lf 55528894341157)) (node (lf 13893197963) (lf 1144016568390221882) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 6789041407241773760524) (lf 16175194343) (lf 16175194343)) (node (lf 3449251) (lf 1153018271562596372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 2953035783) (lf 7674737328758622568468) (lf 1204357)) (node (lf 783718705347707014) (lf 102262903357470) (lf 8191291208715307974694) (lf 783718705347707014)) (node (lf 114912858267791) (lf 1144027563506221134) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074417) (lf 8191020978444014092300) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11476787339) (lf 139647037456428) (lf 999902481436360726) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1035930175722176556) (lf 1153049060304551992) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 140754333843470) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436586065756268) (lf 7969885229540465754124) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1220629) (lf 963872583764852794) (lf 1153040262198132762) (lf 1220629)) (node (lf 3825655849) (lf 1080959576402952238) (lf 3825655849) (lf 3825655849)) (node (lf 1859683) (lf 140754333990944) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 7969732108252646506510) (lf 3227943) (lf 3227943))) (node (node (lf 1269909) (lf 1080989263820882020) (lf 8560289137286418513952) (lf 1269909)) (node (lf 98531217821735768226848774) (lf 131948912263222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 124807724646468) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 8559964871516177481748) (lf 3211609) (lf 3211609)))) (node (node (node (lf 303109) (lf 117656804573214) (lf 846761402407534614) (lf 303109)) (node (lf 11342766245) (lf 1080981565829988382) (lf 891816092124102704) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 1080990361923141722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464106941382832) (lf 6493947545257412608012) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 81605370651179753903570950) (lf 1035923580867362862) (lf 8560226081394077073430) (lf 81605370651179753903570950)) (node (lf 132503030849705) (lf 1026938369496236076) (lf 999917877149286488) (lf 132503030849705)) (node (lf 14564384969) (lf 1130531059751780372) (lf 14564384969) (lf 14564384969)) (node (lf 17249067249) (lf 846758103335731214) (lf 17249067249) (lf 17249067249))) (node (node (lf 84022336846697872777953286) (lf 9060433996) (lf 7231871362397781671968) (lf 84022336846697872777953286)) (node (lf 103916399648923) (lf 98964368621620) (lf 103916399648923) (lf 103916399648923)) (node (lf 130307497435301) (lf 124807321796646) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 1153018271159943182) (lf 3408183) (lf 3408183))) (node (node (lf 18144022454287) (lf 139647037456508) (lf 7305739405685070168100) (lf 18144022454287)) (node (lf 7047028807) (lf 1026922976333365306) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 1022431477910601798) (lf 1859787) (lf 1859787)) (node (lf 3375461) (lf 6789122476433113088020) (lf 3375461) (lf 3375461)))) (node (node (node (lf 204807) (lf 95666437472300) (lf 8191075027137100775446) (lf 204807)) (node (lf 11745452195) (lf 810743593928343596) (lf 1153029268558086192) (lf 11745452195)) (node (lf 114912791167120) (lf 1022405085738827788) (lf 114912791167120) (lf 114912791167120)) (node (lf 1859795) (lf 6789140486433576091660) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1026919680147488820) (lf 1153009475872096282) (lf 2214731789)) (node (lf 3959840787) (lf 131949717749804) (lf 8560181070686570725444) (lf 3959840787)) (node (lf 6376054863) (lf 124807187480602) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 7231799294908138962958) (lf 3195149) (lf 3195149))) (node (node (lf 5972893717) (lf 113255738097669) (lf 7231952427191074488352) (lf 5972893717)) (node (lf 139650796044462) (lf 9371972909123995729972) (lf 139650796044462) (lf 139650796044462)) (node (lf 1071984270166999206) (lf 1022425978875985968) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440961) (lf 936853185627815950) (lf 3440961) (lf 3440961))) (node (node (lf 270353) (lf 95662612267038) (lf 8560226089090658467876) (lf 270353)) (node (lf 15638143177) (lf 1035930175722438714) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 1130525566756962392) (lf 16175177957) (lf 16175177957)) (node (lf 3285391) (lf 1153011674492731412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646725) (lf 6040158213) (lf 855780696290361366) (lf 1646725)) (node (lf 11142328842871013457934) (lf 1080962874132037676) (lf 140750106329144) (lf 11142328842871013457934)) (node (lf 1777875) (lf 140754333827084) (lf 1777875) (lf 1777875)) (node (lf 15638143161) (lf 1153018271025725452) (lf 15638143161) (lf 15638143161))) (node (node (lf 7674638256168252850316) (lf 8926216246) (lf 8560117997202043240474) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 837765194242801710) (lf 1153043564356943952) (lf 103916265447573)) (node (lf 140202699579599) (lf 138001327063072) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 6051252710184853962766) (lf 3211543) (lf 3211543))) (node (node (lf 32437673615371) (lf 1080981567373705302) (lf 140750240350240) (lf 32437673615371)) (node (lf 1613893) (lf 125351037075510) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1130525564609478712) (lf 15638257893) (lf 15638257893)) (node (lf 3391821) (lf 1153040261392826382) (lf 3391821) (lf 3391821))) (node (node (lf 88255274414894044227608580) (lf 5100716062) (lf 8191183122324250886182) (lf 88255274414894044227608580)) (node (lf 44535388872717) (lf 1026938369496236108) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7969633027961332547596) (lf 17114718439) (lf 17114718439)) (node (lf 3391869) (lf 8560117993903508357140) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 972880883537870868) (lf 155655)) (node (lf 8412526037914533249156) (lf 126450682740766) (lf 999902482510102566) (lf 8412526037914533249156)) (node (lf 44535523106831) (lf 8322236492) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 5682263784414951669772) (lf 16040714415) (lf 16040714415))) (node (node (lf 1646745) (lf 125351036813319) (lf 8191147084731138834454) (lf 1646745)) (node (lf 97318524477583) (lf 117653515976748) (lf 7674728341350577111096) (lf 97318524477583)) (node (lf 1613973) (lf 1130494775464869902) (lf 1613973) (lf 1613973)) (node (lf 140753059381432) (lf 1153022669072302092) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 5570207763) (lf 131950321729590) (lf 140750106083354) (lf 5570207763)) (node (lf 846776247694688404) (lf 963865983540887598) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 139652943757518) (lf 1022425977802244128) (lf 139652943757518) (lf 139652943757518)) (node (lf 3277083) (lf 855771899660337166) (lf 3277083) (lf 3277083))) (node (node (lf 10404224882845061103626) (lf 125353251864666) (lf 8560172043696106668064) (lf 10404224882845061103626)) (node (lf 11953940561512800755716) (lf 113255738097718) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175145189) (lf 16845881532) (lf 16175145189) (lf 16175145189)) (node (lf 3457359) (lf 5903633724897170210836) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335431) (lf 8925921310) (lf 8560226080294565445652) (lf 1335431)) (node (lf 1384489) (lf 131948912148510) (lf 1153049059096592422) (lf 1384489)) (node (lf 113813078204559) (lf 1080981565830021206) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856689) (lf 6051207673089068548108) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155085) (lf 837765197262700590) (lf 999903580947988502) (lf 1155085)) (node (lf 1450033) (lf 117653516156972) (lf 127556101046376) (lf 1450033)) (node (lf 118211661586583) (lf 1022413882368851988) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832075870) (lf 1153035863212032012) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1243022086067363844) (lf 1035930177802911802) (lf 6789140497428692369440) (lf 1243022086067363844)) (node (lf 101716906541208) (lf 1144013269854765108) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859779) (lf 1022424878559035428) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 8191102044336818536462) (lf 3457325) (lf 3457325))) (node (node (lf 12684894357) (lf 1080990363332509798) (lf 7674593222366639472676) (lf 12684894357)) (node (lf 127008023044291) (lf 125352647884854) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 127558584090728) (lf 614443) (lf 614443)) (node (lf 3440987) (lf 6789095454835348815892) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1613957) (lf 126452897726494) (lf 1153006177068728342) (lf 1613957)) (node (lf 12416524453) (lf 8322236446) (lf 140750106263600) (lf 12416524453)) (node (lf 7583965263) (lf 1035953266943115364) (lf 7583965263) (lf 7583965263)) (node (lf 958515) (lf 6125039685380314759180) (lf 958515) (lf 958515))) (node (node (lf 113811198697611) (lf 1144009971790233646) (lf 8560289131788860375062) (lf 113811198697611)) (node (lf 131953275027600) (lf 126450683035692) (lf 140753059151976) (lf 131953275027600)) (node (lf 1777817) (lf 1022407285433204758) (lf 1777817) (lf 1777817)) (node (lf 3416479) (lf 8191020979543525720078) (lf 3416479) (lf 3416479))) (node (node (lf 963853893275631750) (lf 131948912148485) (lf 6789194540624220913696) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 8412679166894570913844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1062975421309026468) (lf 1130517866820010022) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211577) (lf 8191183109130111352846) (lf 3211577) (lf 3211577))) (node (node (lf 17044242358287) (lf 113254932512798) (lf 936852087592583204) (lf 17044242358287)) (node (lf 7047094345) (lf 927843783860142138) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1044959921408114758) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 7674566191972782178324) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598041) (lf 9060139052) (lf 7231862349700968775702) (lf 598041)) (node (lf 837765199679471754) (lf 963865983540641836) (lf 8560226095687728234544) (lf 837765199679471754)) (node (lf 1728595) (lf 1022418279878557708) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1153011673955860492) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436219409) (lf 1080962874132037639) (lf 1153012774407028762) (lf 5436219409)) (node (lf 12550824083) (lf 9371756733043346669614) (lf 8560262135479863541828) (lf 12550824083)) (node (lf 8523603999) (lf 1022439171539320858) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 1153003977508569102) (lf 3162383) (lf 3162383))) (node (node (lf 10805780631) (lf 1080977169327194190) (lf 1153022670414479392) (lf 10805780631)) (node (lf 21475295264) (lf 1144013269855338548) (lf 21475295264) (lf 21475295264)) (node (lf 62129454243941) (lf 140749300326448) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178821) (lf 7969876223440722624526) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 95665833492510) (lf 1153049058962374692) (lf 11476967587)) (node (lf 6107537483) (lf 1026922977944174650) (lf 6107537483) (lf 6107537483)) (node (lf 7584210991) (lf 140752723886174) (lf 7584210991) (lf 7584210991)) (node (lf 3506545) (lf 846773496901402644) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 882809990501924884) (lf 286731)) (node (lf 56628540137507) (lf 102259682131998) (lf 936853187238428710) (lf 56628540137507)) (node (lf 100949364644900102929465414) (lf 131949717749836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992464) (lf 6789068428839538032652) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1006739467) (lf 131948911886343) (lf 7231952421693516349462) (lf 1006739467)) (node (lf 105015105904807) (lf 131948911968300) (lf 7969930289725995352120) (lf 105015105904807)) (node (lf 52232775720983) (lf 124807321600014) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 1044938477039058956) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 139646432886789) (lf 1044939577490210842) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 927837186790375470) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5973352481) (lf 1022435873407041568) (lf 5973352481) (lf 5973352481)) (node (lf 3522847) (lf 7969714093854136991758) (lf 3522847) (lf 3522847))) (node (node (lf 12550627467) (lf 131950455947354) (lf 1153030366995988512) (lf 12550627467)) (node (lf 1026930679425286276) (lf 117653784674358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 124809066807384) (lf 15638241449) (lf 15638241449)) (node (lf 3244369) (lf 6789077440436839301140) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 102258473943047) (lf 8560289130689348747284) (lf 1597579)) (node (lf 7046766631) (lf 113255738097694) (lf 7305739412282139934768) (lf 7046766631)) (node (lf 131405532684431) (lf 9371972927815693402198) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314353) (lf 7231799293808627335180) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9887797121270329483268) (lf 927837189810274350) (lf 8191237156723686408214) (lf 9887797121270329483268)) (node (lf 7583703087) (lf 8322121772) (lf 140750643232836) (lf 7583703087)) (node (lf 972895731106496662) (lf 1022425976996937748) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304358756543) (lf 1153043559793541132) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1253525) (lf 1080966172666970119) (lf 7969732118148251156512) (lf 1253525)) (node (lf 1414197357163397146) (lf 837768495059386420) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 64328208785445) (lf 1130525563267301412) (lf 64328208785445) (lf 64328208785445)) (node (lf 3440943) (lf 855780695753490446) (lf 3440943) (lf 3440943))) (node (node (lf 1548449) (lf 1144040758115811430) (lf 6789194542823244169252) (lf 1548449)) (node (lf 8486466154191170060422) (lf 1144040757645852726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 1022431477776384068) (lf 2056429) (lf 2056429)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 131950455947294) (lf 6789122477532624715798) (lf 319495)) (node (lf 15637881001) (lf 1144039658134208542) (lf 972881984928546864) (lf 15637881001)) (node (lf 5436448785) (lf 1080990362728530022) (lf 5436448785) (lf 5436448785)) (node (lf 811091) (lf 855771899526119436) (lf 811091) (lf 811091))) (node (node (lf 927837190414786694) (lf 98964972601396) (lf 6789122479731647971354) (lf 927837190414786694)) (node (lf 3691421747) (lf 1035953265466703916) (lf 140750777466950) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 1022431474689376278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 5903633721598635327502) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 8322121733) (lf 7674638256163890004000) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1026919677798596660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 140752723427366) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 882808890587643918) (lf 3440955) (lf 3440955))) (node (node (lf 10551960966121102983190) (lf 126450682658846) (lf 140750240383012) (lf 10551960966121102983190)) (node (lf 14564270279) (lf 963872580879171642) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 1022439175163199568) (lf 7584194605) (lf 7584194605)) (node (lf 3211625) (lf 1153009475469443092) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1187975) (lf 102263641554988) (lf 1153011674626949142) (lf 1187975)) (node (lf 11068532859376786292772) (lf 95665833492524) (lf 1153040263674527792) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 1022431474018287628) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 846773496364531724) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 1144013270325116980) (lf 7674638252865355120666) (lf 14026940559)) (node (lf 11363716797751741530148) (lf 95663551856686) (lf 8191327255104513048646) (lf 11363716797751741530148)) (node (lf 69825364451407) (lf 140754333941786) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 6789095451536813932558) (lf 3178773) (lf 3178773))) (node (node (lf 12416393365) (lf 1144027564110495822) (lf 999902482107449376) (lf 12416393365)) (node (lf 4765294659) (lf 102260621656118) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 138001327259704) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293509) (lf 8191246159524894654478) (lf 3293509) (lf 3293509))) (node (node (lf 8338730055520019054755) (lf 927840484519739422) (lf 7674638259462424887334) (lf 8338730055520019054755)) (node (lf 6107521091) (lf 9371981919621785370682) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 5903597691702104670220) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 7969786154746709934100) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 9059942405) (lf 7674728321559367811092) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1026922976333217822) (lf 7969885243834116915238) (lf 88859811120682653817520134)) (node (lf 122609573945547) (lf 9371909873022863589454) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312604388730732592) (lf 7305577262904345001996) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476770955) (lf 139646432804869) (lf 1153022669743390742) (lf 11476770955)) (node (lf 131403384938639) (lf 963872580610506796) (lf 8191327247407931654200) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 1130525561790906382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436586065756268) (lf 140750240186380) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013756563) (lf 102263507484730) (lf 8560226083593100328986) (lf 12013756563)) (node (lf 1515577) (lf 1080959575597465646) (lf 1515577) (lf 1515577)) (node (lf 193520355377184) (lf 1044959918857977888) (lf 193520355377184) (lf 193520355377184)) (node (lf 3260709) (lf 6493992582353198022670) (lf 3260709) (lf 3260709))) (node (node (lf 1319067) (lf 139647037456474) (lf 1153035864554209312) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 1144031961552699446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 17181728956) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 7674521155976508391444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 9060319262) (lf 6051225692985136201750) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 113258019799070) (lf 1153022671488221232) (lf 3825606697)) (node (lf 8781587041621250719886) (lf 1035953265466703962) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107210014896) (lf 1153003977374351372) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 43432789811215) (lf 1026916381478387758) (lf 8191246163922941165590) (lf 43432789811215)) (node (lf 7583703081) (lf 1080977167783411756) (lf 999913479102775376) (lf 7583703081)) (node (lf 5973401673) (lf 1022439171136667668) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118423230) (lf 5903624714399380570126) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 30238650343447) (lf 1144016568994218042) (lf 6494001599448057430048) (lf 30238650343447)) (node (lf 105016045559979) (lf 98962086920244) (lf 105016045559979) (lf 105016045559979)) (node (lf 130307766132933) (lf 1022413883576811558) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424565) (lf 7969786151448175050766) (lf 3424565) (lf 3424565))) (node (node (lf 1548429) (lf 1144046255673950320) (lf 8560081973902582349860) (lf 1548429)) (node (lf 4899528773) (lf 927843783054819386) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 1130525565414785092) (lf 2056431) (lf 2056431)) (node (lf 3473761) (lf 6051252713483388846100) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1368199) (lf 9060712478) (lf 7305631311597431685142) (lf 1368199)) (node (lf 3959791659) (lf 131949717749790) (lf 7674728336952530599984) (lf 3959791659)) (node (lf 132505178595529) (lf 124805308178464) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056419) (lf 8191075021639542636556) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 98965106933812) (lf 7674566195271317061658) (lf 2214731791)) (node (lf 3959873587) (lf 1080990361923141676) (lf 140752388079710) (lf 3959873587)) (node (lf 6376087631) (lf 1130525562327777302) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 6789077437138304417806) (lf 3293449) (lf 3293449))) (node (node (lf 5972893719) (lf 139646903238732) (lf 1153018272367902752) (lf 5972893719)) (node (lf 12819316910) (lf 1144013269855060020) (lf 12819316910) (lf 12819316910)) (node (lf 128108608413863) (lf 138001327194160) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 1044938477173276686) (lf 3350935) (lf 3350935))) (node (node (lf 2214846481) (lf 810743593928343582) (lf 7969885242734605287460) (lf 2214846481)) (node (lf 15638012101) (lf 963872583160873018) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 140752723771472) (lf 8389501005) (lf 8389501005)) (node (lf 3391851) (lf 7305649324896429572116) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1187973) (lf 113258757996588) (lf 1153012774138593302) (lf 1187973)) (node (lf 26941189316623) (lf 963869282075574316) (lf 936852088934760504) (lf 26941189316623)) (node (lf 1728659) (lf 1130525561656688652) (lf 1728659) (lf 1728659)) (node (lf 17248887001) (lf 7674638245168773726220) (lf 17248887001) (lf 17248887001))) (node (node (lf 11879587985) (lf 8926101558) (lf 1153018271965249562) (lf 11879587985)) (node (lf 101716973740181) (lf 837765193303277614) (lf 8191327260602071187536) (lf 101716973740181)) (node (lf 52232641437727) (lf 1022418281220735008) (lf 52232641437727) (lf 52232641437727)) (node (lf 3293461) (lf 7674539167076483022862) (lf 3293461) (lf 3293461))) (node (node (lf 7969822190145161576596) (lf 1035945571099918422) (lf 936853186835775520) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 113254932774966) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960348811304) (lf 1022431476971077688) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260743) (lf 1153035863346249742) (lf 3260743) (lf 3260743))) (node (node (lf 88253503491431971867082756) (lf 98964368424990) (lf 1153018272770555942) (lf 88253503491431971867082756)) (node (lf 113263322349706) (lf 1080977167783411788) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114734831) (lf 855762003921321996) (lf 17114734831) (lf 17114734831)) (node (lf 3187075) (lf 846777894947979284) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 9060057118) (lf 8191246162823429537812) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1144016568389681182) (lf 1153035864956862502) (lf 8486285992611741450374)) (node (lf 131406606508239) (lf 8486529207877977800782) (lf 131406606508239) (lf 131406606508239)) (node (lf 141303419363537) (lf 8559955859918876213260) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13624270987) (lf 810743599364210734) (lf 1044938477710147606) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1080966172666970156) (lf 108864403374150) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 1022401787740766228) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089087) (lf 1153030365653811212) (lf 2089087) (lf 2089087))) (node (node (lf 10182836929063844724740) (lf 963872580610506759) (lf 1153043560733065242) (lf 10182836929063844724740)) (node (lf 3825655833) (lf 1144009971320455214) (lf 3825655833) (lf 3825655833)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 8560027918612425900046) (lf 3309863) (lf 3309863))) (node (node (lf 12684845197) (lf 1080989262411497479) (lf 1153043561135718432) (lf 12684845197)) (node (lf 118211393167559) (lf 8322236470) (lf 118211393167559) (lf 118211393167559)) (node (lf 909387) (lf 124808529952848) (lf 909387) (lf 909387)) (node (lf 3277145) (lf 1153003977911222292) (lf 3277145) (lf 3277145)))) (node (node (node (lf 565253) (lf 8926216222) (lf 855768601662275606) (lf 565253)) (node (lf 11879653543) (lf 117656066375710) (lf 936852088397889584) (lf 11879653543)) (node (lf 1712209) (lf 126452159529050) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 6789095450437302304780) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 81605370723237347941498886) (lf 1080959577006932014) (lf 1153035863883120662) (lf 81605370723237347941498886)) (node (lf 132503030849681) (lf 1080981565829988396) (lf 1044953873423073368) (lf 132503030849681)) (node (lf 1777879) (lf 140752723279892) (lf 1777879) (lf 1777879)) (node (lf 17249059056) (lf 855765302590472206) (lf 17249059056) (lf 17249059056))) (node (node (lf 84023517438318590189256710) (lf 125353251864652) (lf 7305658338692754096160) (lf 84023517438318590189256710)) (node (lf 105015911276715) (lf 1144013269854945332) (lf 105015911276715) (lf 105015911276715)) (node (lf 1062977070778040516) (lf 1022424878693253158) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3424567) (lf 846777894545326094) (lf 3424567) (lf 3424567))) (node (node (lf 52229017165851) (lf 95660598984734) (lf 7674674287159932289060) (lf 52229017165851)) (node (lf 5436416069) (lf 1035930175722324026) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 1130517868967493702) (lf 1859755) (lf 1859755)) (node (lf 3424613) (lf 846764700808249364) (lf 3424613) (lf 3424613)))) (node (node (node (lf 598023) (lf 95660598984711) (lf 8560009908611962896406) (lf 598023)) (node (lf 12550791339) (lf 95661135872044) (lf 7674737344151785357360) (lf 12550791339)) (node (lf 1080978823360086160) (lf 1130491476795719692) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 7231862344203410636812) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1035926879268028468) (lf 6493992588950267789338) (lf 3288473613)) (node (lf 12550840499) (lf 139646433460268) (lf 7969930296323065118788) (lf 12550840499)) (node (lf 8523604055) (lf 1022424877887946778) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 7305586271203111387150) (lf 3244301) (lf 3244301))) (node (node (lf 3825475609) (lf 113258758094926) (lf 7674674284960909033504) (lf 3825475609)) (node (lf 17047216302) (lf 1035926878664048692) (lf 17047216302) (lf 17047216302)) (node (lf 8781695141208057757862) (lf 1022431476434206768) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473729) (lf 999903580411117582) (lf 3473729) (lf 3473729))) (node (node (lf 10805772432) (lf 927837185984806942) (lf 1153035864822644772) (lf 10805772432)) (node (lf 8560262142083443769540) (lf 1080966172667232314) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16108069092) (lf 1044959922616074328) (lf 16108069092) (lf 16108069092)) (node (lf 3375473) (lf 6494001592850987663380) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1253521) (lf 8926216236) (lf 7231916392896497319958) (lf 1253521)) (node (lf 97318524510375) (lf 98964368425004) (lf 936853188446388280) (lf 97318524510375)) (node (lf 14564352197) (lf 1022399588314824718) (lf 14564352197) (lf 14564352197)) (node (lf 17181769944) (lf 846777894411108364) (lf 17181769944) (lf 17181769944))) (node (node (lf 1204243) (lf 9060433974) (lf 1153022670011826202) (lf 1204243)) (node (lf 101716973625493) (lf 8855274920576303972398) (lf 1153049061915164752) (lf 101716973625493)) (node (lf 139652943757518) (lf 124807321747488) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227927) (lf 6125039686479826386958) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659787) (lf 117656670666838) (lf 7305793446681575456800) (lf 50029859659787)) (node (lf 55530505183301) (lf 126450682921014) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175145191) (lf 1044959920468590648) (lf 16175145191) (lf 16175145191)) (node (lf 3440973) (lf 8560289127390813863950) (lf 3440973) (lf 3440973))) (node (node (lf 125906229436579) (lf 113254932594718) (lf 8560118003799113007142) (lf 125906229436579)) (node (lf 12249124497688531386436) (lf 1080981565829988428) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 8190993956846249820172) (lf 16040911055) (lf 16040911055)) (node (lf 3416479) (lf 1153022669609173012) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286727) (lf 3359103) (lf 999902481302142996) (lf 286727)) (node (lf 1026919682161262724) (lf 131948911968286) (lf 1044938478783889446) (lf 1026919682161262724)) (node (lf 52232238784527) (lf 139646433181772) (lf 52232238784527) (lf 52232238784527)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 1646761) (lf 125353386082348) (lf 8560081966206000955414) (lf 1646761)) (node (lf 105015240155279) (lf 6040240172) (lf 8560172056890246201400) (lf 105015240155279)) (node (lf 118761350267028) (lf 1022413881966198798) (lf 118761350267028) (lf 118761350267028)) (node (lf 1024123) (lf 104466222252044) (lf 1024123) (lf 1024123))) (node (node (lf 1812127763) (lf 131950455947318) (lf 936853186433122330) (lf 1812127763)) (node (lf 846777897163456660) (lf 95663552036910) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6376071249) (lf 1130512368859136032) (lf 6376071249) (lf 6376071249)) (node (lf 3359007) (lf 7231844330904412749838) (lf 3359007) (lf 3359007))) (node (node (lf 10404368998033136959498) (lf 125353386082394) (lf 1153029267484344352) (lf 10404368998033136959498)) (node (lf 13490495683) (lf 1026933971449659446) (lf 13490495683) (lf 13490495683)) (node (lf 132506789388489) (lf 124807724630084) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490127) (lf 6051207677487115059220) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597575) (lf 9060139038) (lf 1153035863748902932) (lf 1597575)) (node (lf 2751782949) (lf 8322121758) (lf 846777896827027504) (lf 2751782949)) (node (lf 122609439694991) (lf 117656066408534) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419347153) (lf 6493929530858903093260) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9887652990688889487364) (lf 95666437718062) (lf 1044939577221775382) (lf 9887652990688889487364)) (node (lf 3288719405) (lf 6040420396) (lf 17181425852) (lf 3288719405)) (node (lf 122609976533143) (lf 1022418280415428628) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529118) (lf 8191327223218675843084) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12147925139) (lf 1035930177937129530) (lf 846766900636844064) (lf 12147925139)) (node (lf 1531963) (lf 837768491838160948) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 1022425978070679588) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 1153012773601722382) (lf 3522861) (lf 3522861))) (node (node (lf 1319061) (lf 1080990363466727526) (lf 7969741127546529169444) (lf 1319061)) (node (lf 127008023109831) (lf 1144039658134208566) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 17181728958) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473755) (lf 846761402273316884) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 131948911771653) (lf 6051252714582900473878) (lf 1105927)) (node (lf 15637749925) (lf 139646433181726) (lf 882809992380973104) (lf 15637749925)) (node (lf 5436448841) (lf 9371981942711529554020) (lf 5436448841) (lf 5436448841)) (node (lf 974947) (lf 6493974566855176880140) (lf 974947) (lf 974947))) (node (node (lf 783705509597364358) (lf 1144009971924451374) (lf 1153043560464629782) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 131948912263212) (lf 140750643249220) (lf 1080961229026295952)) (node (lf 12765696389844703002698) (lf 1130494776001740822) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 8559955861018387841038) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 131950321729612) (lf 846773497706709024) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 8855401024664405458996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 1022435873809694758) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 8560117990604973473806) (lf 3309881) (lf 3309881))) (node (node (lf 52228882915351) (lf 117653515894814) (lf 999902482375884836) (lf 52228882915351)) (node (lf 7047159881) (lf 8486430117691059191866) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 140752723689542) (lf 7584194661) (lf 7584194661)) (node (lf 3457383) (lf 7969714097152671875092) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598057) (lf 102258474057733) (lf 7674584207470803320854) (lf 598057)) (node (lf 24741897609229) (lf 95663551791148) (lf 1153035865627951152) (lf 24741897609229)) (node (lf 6107619411) (lf 124807187365900) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 6494001588452941152268) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956877) (lf 98964972994612) (lf 6789194537325686030362) (lf 9731956877)) (node (lf 837768498751226002) (lf 837765192095285294) (lf 8191291226307494019142) (lf 837768498751226002)) (node (lf 52232909938767) (lf 1130525562596212762) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 5903651735997144842254) (lf 3211535) (lf 3211535))) (node (node (lf 12416393367) (lf 113258624155726) (lf 104466222415904) (lf 12416393367)) (node (lf 21475229728) (lf 102259682132022) (lf 21475229728) (lf 21475229728)) (node (lf 57731273498697) (lf 140752723509296) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195205) (lf 1153029266276384782) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 98959670804510) (lf 6789194543922755797030) (lf 12013838499)) (node (lf 5302214723) (lf 9371972912422530613306) (lf 5302214723) (lf 5302214723)) (node (lf 8523735143) (lf 140754334498910) (lf 8523735143) (lf 8523735143)) (node (lf 3539313) (lf 855780696156143636) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 936853186030469140) (lf 548875)) (node (lf 56628540203047) (lf 927843783054671902) (lf 999903582021730342) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 1144046255204073548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992432) (lf 846758103201513484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812045835) (lf 131950455947308) (lf 7674674279463350894614) (lf 1812045835)) (node (lf 96218744414351) (lf 8321941548) (lf 8191291218610912624696) (lf 96218744414351)) (node (lf 48934106488855) (lf 1022424877082640398) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 140750105968652) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 139646903238710) (lf 140750240301082) (lf 10403111059)) (node (lf 11437512781245968695318) (lf 8855364992568851546158) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 193520355442768) (lf 1130522264463933472) (lf 193520355442768) (lf 193520355442768)) (node (lf 3178789) (lf 8191075022739054264334) (lf 3178789) (lf 3178789))) (node (node (lf 102264984453258) (lf 8926494810) (lf 7969930276531855818784) (lf 102264984453258)) (node (lf 1630279) (lf 1035945568885194806) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 138003206340696) (lf 16175145161) (lf 16175145161)) (node (lf 3260753) (lf 846759203250028564) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 102263641554974) (lf 1153043560330412052) (lf 1335443)) (node (lf 3288670245) (lf 1026933971449659422) (lf 7674674293757002055728) (lf 3288670245)) (node (lf 131406606491791) (lf 9371981935014948159574) (lf 131406606491791) (lf 131406606491791)) (node (lf 132506789224625) (lf 7674521151578461880332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940491) (lf 963865986695086126) (lf 8560172038198548529174) (lf 9731940491)) (node (lf 3288703017) (lf 139646433067052) (lf 936857586761334854) (lf 3288703017)) (node (lf 999917878962077846) (lf 1022431474555158548) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140203773386943) (lf 1153049057351761932) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12147957909) (lf 102263507877946) (lf 8191093047033168429088) (lf 12147957909)) (node (lf 11585104749883086422042) (lf 9371783757939645825076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280644) (lf 1044959919126413348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 7231916388498450808846) (lf 3457327) (lf 3457327))) (node (node (lf 12684796045) (lf 1144040758250029158) (lf 846773497975144484) (lf 12684796045)) (node (lf 8486466157489772093574) (lf 131949717749814) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 1130517868833275972) (lf 1941707) (lf 1941707)) (node (lf 3375457) (lf 7674539170375017906196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 8321744901) (lf 846764700942467094) (lf 581639)) (node (lf 8560118009301034123428) (lf 1080990361923141662) (lf 999903582692818992) (lf 8560118009301034123428)) (node (lf 7583965257) (lf 9372026979807314968678) (lf 7583965257) (lf 7583965257)) (node (lf 811059) (lf 7231844329804901122060) (lf 811059) (lf 811059))) (node (node (lf 927837190347636870) (lf 927840488210939956) (lf 846764701210902554) (lf 927837190347636870)) (node (lf 3959857203) (lf 1080989262411497516) (lf 972891881472720976) (lf 3959857203)) (node (lf 104576584825607806998102042) (lf 1130517865746268182) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 6051207674188580175886) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 8926494796) (lf 7969786161343779700768) (lf 1677910037)) (node (lf 12685107381) (lf 1035926877187555380) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 1022418282294476848) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473723) (lf 936852086116188174) (lf 3473723) (lf 3473723))) (node (node (lf 10551960966121102983182) (lf 131948911886366) (lf 7674728330355460833316) (lf 10551960966121102983182)) (node (lf 15638012103) (lf 8412679170193105797178) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 1130525566220091472) (lf 8389501029) (lf 8389501029)) (node (lf 3260777) (lf 6493992585651732906004) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1253511) (lf 8926101548) (lf 6494001593950499291158) (lf 1253511)) (node (lf 11068532859376786292748) (lf 1144009971319816236) (lf 1153043562209460272) (lf 11068532859376786292748)) (node (lf 6107586579) (lf 1130517865075179532) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 855780695619272716) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1144013269854748679) (lf 7969786158045244817434) (lf 10805715085)) (node (lf 11363716797751741530132) (lf 1026916379263418414) (lf 1153040265150922822) (lf 11363716797751741530132)) (node (lf 52232909873183) (lf 1022407286104293408) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195157) (lf 846761401870663694) (lf 3195157) (lf 3195157))) (node (node (lf 12416458905) (lf 117656670388310) (lf 1044938478381236256) (lf 12416458905)) (node (lf 97322144410151951708749891) (lf 1026922976333217846) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454227497) (lf 124807321944120) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342661) (lf 1153030365788028942) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 963869282075574302) (lf 7969786164642314584102) (lf 1351717)) (node (lf 6107521035) (lf 1080966173472718906) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 6124958620587021942796) (lf 8523735087) (lf 8523735087)) (node (lf 3539315) (lf 8191147083631627206676) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2953035781) (lf 7969876226739257507860) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1035930175722176542) (lf 8191246172719034187814) (lf 127005338443943)) (node (lf 114912858300559) (lf 1080977167783510094) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363561) (lf 7674512144379207122956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624254603) (lf 139646903238700) (lf 104466222333974) (lf 13624254603)) (node (lf 131404458745999) (lf 102260621656108) (lf 8560289150480558047288) (lf 131404458745999)) (node (lf 103367511432038389123694614) (lf 1044959917650018318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208915598884980) (lf 1153029266142167052) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14161240211) (lf 927843786880041018) (lf 1153035864151556122) (lf 14161240211)) (node (lf 3825655861) (lf 1144009971320176686) (lf 3825655861) (lf 3825655861)) (node (lf 1585318751787155488) (lf 1130531060557086752) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3309861) (lf 6789140487533087719438) (lf 3309861) (lf 3309861))) (node (node (lf 10403094669) (lf 1035953267547095140) (lf 8560262115688654241824) (lf 10403094669)) (node (lf 98531217785703672605851654) (lf 125351037190198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 17181409403) (lf 893027) (lf 893027)) (node (lf 3490135) (lf 7969669061156398088212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106501) (lf 113258757996574) (lf 6493947550754970746902) (lf 106501)) (node (lf 7046832169) (lf 1144027563506122782) (lf 104466222546992) (lf 7046832169)) (node (lf 8781650092566125297806) (lf 125352647884890) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8892402629997261095088) (lf 5903651734897633214476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 43433863667727) (lf 1026916381612605486) (lf 1153030366324899862) (lf 43433863667727)) (node (lf 7583703057) (lf 113258019799084) (lf 1044949475376562256) (lf 7583703057)) (node (lf 5973401625) (lf 1130525562193559572) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099197104318) (lf 6493920524759159963662) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30238650327059) (lf 117656670355532) (lf 6789149504627947126816) (lf 30238650327059)) (node (lf 105016045559963) (lf 1026919677798481972) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132901) (lf 1022418281623388198) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473717) (lf 8191147080333092323342) (lf 3473717) (lf 3473717))) (node (node (lf 846764701211852940) (lf 1144046255808168048) (lf 1153018272636338212) (lf 846764701211852940)) (node (lf 5436416071) (lf 963872580610654266) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 1044959921273897028) (lf 1958091) (lf 1958091)) (node (lf 3490145) (lf 6125039689778361270292) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 139646903238686) (lf 7674566193072293806102) (lf 1630343)) (node (lf 3959808043) (lf 1144046255204073502) (lf 7969876242132420296752) (lf 3959808043)) (node (lf 132505178595473) (lf 1022395190134030348) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056403) (lf 8560009903114404757516) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 1026919680013271092) (lf 8191075029336124031002) (lf 3288473615)) (node (lf 3691405347) (lf 126452159529004) (lf 140753059168360) (lf 3691405347)) (node (lf 8523604059) (lf 1022405086678351898) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 846759202847375374) (lf 3326217) (lf 3326217))) (node (node (lf 2214797333) (lf 139647037456460) (lf 846777895753285664) (lf 2214797333)) (node (lf 139650796044462) (lf 8855464075059188760628) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 124807321878576) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375425) (lf 140750105985038) (lf 3375425) (lf 3375425))) (node (node (lf 270367) (lf 95661135872030) (lf 1153030367264423972) (lf 270367)) (node (lf 14564335817) (lf 9371909862027747311674) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 140754334384208) (lf 8389500973) (lf 8389500973)) (node (lf 3457387) (lf 7674584206371291693076) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1253509) (lf 117656670355500) (lf 6789194535126662774806) (lf 1253509)) (node (lf 25841409253391) (lf 98962086723628) (lf 999902483718062136) (lf 25841409253391)) (node (lf 14430134467) (lf 1044959917515800588) (lf 14430134467) (lf 14430134467)) (node (lf 17248886969) (lf 7969786150348663422988) (lf 17248886969) (lf 17248886969))) (node (node (lf 14027071633) (lf 113258757996598) (lf 7674674281662374150170) (lf 14027071633)) (node (lf 103915996995749) (lf 7600896323561772761134) (lf 8560262142076933308496) (lf 103915996995749)) (node (lf 69825364418591) (lf 1130504672277626912) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326229) (lf 8559982882616152113166) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 1080981565829988357) (lf 999903581619077152) (lf 1269787)) (node (lf 14161600707) (lf 117653516156982) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960214593576) (lf 1130517868027969592) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3342663) (lf 8191327224318187470862) (lf 3342663) (lf 3342663))) (node (node (lf 88255274378863047984037892) (lf 1144013269854748702) (lf 855785095410679846) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 113258019799116) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 7305550241306580729868) (lf 16175194319) (lf 16175194319)) (node (lf 3219847) (lf 7231952420594004721684) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 95666571690014) (lf 1153030366190682132) (lf 1597573)) (node (lf 1035920284480454790) (lf 113254932774942) (lf 8191327237512327004198) (lf 1035920284480454790)) (node (lf 122609573945487) (lf 8855473096552094679118) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507191877809) (lf 1153002877862707212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476885643) (lf 95666437537838) (lf 140750106050582) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 102262903357484) (lf 114361961513040) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 1022405086275698708) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529118) (lf 7969930265536739541004) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1243006692703223812) (lf 102263507599418) (lf 1153049058291286042) (lf 1243006692703223812)) (node (lf 11511025036863824265240) (lf 837768490630168628) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 1022413883442593828) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 1153011674090078222) (lf 3375405) (lf 3375405))) (node (node (lf 1269901) (lf 125353252061284) (lf 1153049058693939232) (lf 1269901)) (node (lf 127007486189767) (lf 139646433181750) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 138002669486160) (lf 909355) (lf 909355)) (node (lf 3342681) (lf 5903651739295679725588) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1155205) (lf 9060433950) (lf 7305604289999667413014) (lf 1155205)) (node (lf 12416524455) (lf 1144031961552699422) (lf 972880885416919088) (lf 12416524455)) (node (lf 5436465229) (lf 131949717749850) (lf 5436465229) (lf 5436465229)) (node (lf 974965) (lf 8191048000041778364428) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590043142) (lf 1080959577141149742) (lf 8191327228716233981974) (lf 81605370723245044590043142)) (node (lf 97318457376912) (lf 117656066375724) (lf 140751985410136) (lf 97318457376912)) (node (lf 14564384969) (lf 140754333892628) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 7231790287708884205582) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 125351037075463) (lf 8191102054232423186464) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 8486430114392524308532) (lf 105015911276699) (lf 105015911276699)) (node (lf 1062977070778040484) (lf 1022425978204897318) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473719) (lf 7231952417295469838350) (lf 3473719) (lf 3473719))) (node (node (lf 18144022421519) (lf 3624239134) (lf 8560118002699601379364) (lf 18144022421519)) (node (lf 5973286981) (lf 1080966172667117626) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1022435875957178438) (lf 2056395) (lf 2056395)) (node (lf 3457381) (lf 855771900062990356) (lf 3457381) (lf 3457381)))) (node (node (node (lf 335889) (lf 95666571690028) (lf 1153009475603660822) (lf 335889)) (node (lf 11745452171) (lf 837765192095219756) (lf 1153030368069730352) (lf 11745452171)) (node (lf 131955422773392) (lf 1022407284762116108) (lf 131955422773392) (lf 131955422773392)) (node (lf 1728691) (lf 7674584201973245181964) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1035926879402246196) (lf 1153011674895384602) (lf 5435957261)) (node (lf 12148170915) (lf 6862999539014284247086) (lf 8560226106682844512324) (lf 12148170915)) (node (lf 6376054815) (lf 1022425977399590938) (lf 6376054815) (lf 6376054815)) (node (lf 3260685) (lf 7674521152677973508110) (lf 3260685) (lf 3260685))) (node (node (lf 5972959257) (lf 1026933973798649934) (lf 7969822190140798730272) (lf 5972959257)) (node (lf 3825606689) (lf 9371981916323250487348) (lf 3825606689) (lf 3825606689)) (node (lf 1044962122311188646) (lf 1022439173015715888) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3522881) (lf 1044939576684904462) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 963865983540641822) (lf 8191327236412815376420) (lf 1335331)) (node (lf 1663051) (lf 102262903619642) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 140752723837016) (lf 7584211047) (lf 7584211047)) (node (lf 3408241) (lf 8560036929110215540756) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1384593) (lf 6040158215) (lf 7305703369191469744150) (lf 1384593)) (node (lf 105015240155307) (lf 1144013269854748716) (lf 999903583229689912) (lf 105015240155307)) (node (lf 1728709) (lf 1022405085873045518) (lf 1728709) (lf 1728709)) (node (lf 17181769912) (lf 7231952416195958210572) (lf 17181769912) (lf 17181769912))) (node (node (lf 1543675923) (lf 125353251864630) (lf 104466222366746) (lf 1543675923)) (node (lf 846777897163571364) (lf 837765196524503086) (lf 8560289168072744091736) (lf 846777897163571364)) (node (lf 14967029966) (lf 138001461280800) (lf 14967029966) (lf 14967029966)) (node (lf 3277079) (lf 6493974567954688507918) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 117656804884566) (lf 7674728328156437577760) (lf 50031738740763)) (node (lf 11953832472922519257092) (lf 131948912148534) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404841) (lf 140752723574840) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 1153043559927758862) (lf 3457357) (lf 3457357))) (node (node (lf 125906229469349) (lf 117653515976734) (lf 1153022670817132582) (lf 125906229469349)) (node (lf 12249124497688531386380) (lf 117656066375756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 8559928838321111941132) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 104466222317588) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p36168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32146638d411a9212442058958a8d70d7c68d546981fe04f2a32c68f28ca519e26984d509ae3052a32c68f1827304c61484db1835304e26e84e11825518e0b48142a8c30eb421d545f8cd219c45d9545d861e2034a2dc7f30e79516633394578fe61fb432946e58fea1b92a2ac35905354eae33485e7095a12ac268838f0d4e4eac2a5545384aa4e8aa28d4250e9d1b6e3fb86daa89f05c4a26c0f50111512e1eb867c930f13143404985930e2614044544980d207dca23c7110d9d1b4e369811f0fb61bca3c6c6d10fe21e32a22c2e90649510e0248037011a034c05c81f90dd21c4e3f88712a88326844d180889b5336a49afc68f26bd50fe0768088a87b4c441b1543b82e60222a1cc255065950de2fc829ea86b0cb4a1784cea86708bc0fa543181ee07740428460a7a31a3c30193d0a85f1d4c3b087aaa85b1a3c2fd86b2a67314543d0d3390f4150ae07a81dc8f2b1fcc3ca47878f721e1aa14c173049203e404454278ec21d4a39fc73f284b1f8c3e353a58b4e4e943a75423854e09eaa10c3a70ab1507e4038749283b1a24350864b0651506e99e87f8a7471a349d153458d1a05fc98a832b0b4a4d12a0cc46709a6131aa0bc68d02fe1364265541581f2118c04382c88d971e840eb86cb0f5e1452a09c7fd0f611b163fd86c50f624fbaa08c7f90f0720243c1540f8cd2179c34f540d81d60322a05c7a3278150264048756a80f0a9c1b3540587aa0222380c7f50e014e4e9c980688e8f1eb43a3540388ce1252a00c5e10d3d4ffe3eb85a6a7fb17d435853fb8bf20a6a351c6870cd61a8a9fcc6c50ff54fde2208610a76f1a2c1f285d5276d4d2e331934aa7eb09742e153f38d220d4c30186b8a7e320243d053c18d16132c264859d27811a9634486a4a7df075c28a53ed8bda1a929f5c6870bae0a9c34c93e986ce4f9e3fd87fd0eb14d1e99c87828f6f19b435147a38d0e201c40586cb0d8a1fe43d193468d8f1b1c3db53e5821e052a9f1c5e126854f4e2eb93d30d3d0b16239847500690b06162807f05814f863d086cb0fba18429efc5ef27bb1a2433686a0a7b70fcc1f88034a7b31a24349873127af1a2433485e70d41153e28f854ea7ab148c2fe83a70ac14f4e3988698a7a30d4c35953cf848208ec29f53cd8a46149c10e47d38b4e1fe440487d28f531b1c3d453cb8baa13b434493c90d261fe436587a1100e4cc29e4c4ed07d217b4344863f0c861a7c22f84c6a78f1ff43d1445f88be1e8a9e2c8070d961f749e1c2b30c1d4eae9d5880ca783192434f53bf8a4a149c01a53bd888a4b4a279c66b09e61a7a3bfc7e30efd4eee3fd87fd0fbd46e611c823323714ee623884aca76f202c36287a3100e1b2c3fc86930c86131a9dac5e127671a2435053b1856618429d7c1eb04454eb612e829e8e634e5c40346c98d921cc29d5c7f30f891f563ea85a6a75303c416353a78b4e1e9c9d2c7e30fad4e8e16a8328a7431694207469f8d121a7a9cfc4c707fe4e763d088090ef14e6e8a4907b037243aa9ccc7a1272f20243fc472f8fc61cba0a2c0cf019a00a403e8144a72b015410d85ff26a54e4e3ed86d2a7230dc41d5410d80aa08f4141821a821704340858660a71f0b741a2538d8cbe12a29c5d38b228a08e48a9538b846a08dc8b15389a712465c1e2918ea7130f1c1e19192a70f01040b68088a70b15541e7936ca707148c2ab85c2a703078c101537f882a116a8c5d37b230a0ef48c9517da2fa462c1da9184a2fb0eec1e0917ca6fb108c1ba83a8a6f70f141e0917e8763108c1d84001801e00041bf5121845208bc8905379a6f245041139130a6f308b41199120a6ef08a411b9140a6db01549b6537585060d529b9c2370466448a9b8c055047e02229b7c3550c060d629b6c21f00660eb29b5c3cb083211829b4c62b08c54d9e02b83cf01114d968cf860b23294d8e89786ad22653f267e686ad1f914d868a886ad22a94d7e3488358a6bb148c9adc68f0cc14d661828324a6af0be419247118fee1c429a7c055269d4d4e11d9352a6ab05bc0ee535380aa078c10f5351a32619dc8ca534f843e007404447718fea1dc29a6c6872692132c19587a10c8a4d2e36587f90d354d2634387490ea21b2c36387f90f524d1e26484cb0c86166434d53458ca213329a1c6890cda1a9a9a0c3d90111165e2cb869b0ff21b2c3a487e90652168c32945978b2e166c32983290fda1fcc3a6533f8c0a10ea99ec8090e914cee996850ea67320243d7445f8d8a202a22cc4590102117a99bc43f0a294c7e28e86670ba64c7a99ac31706c930ee16e830495ab2b5461d8c4ca64f148429e4c4f8dfa1fc43744c3b8bae313c61d86cb0ff21a2434c4c3b989e201c99384d718754c9e627932726671a2435153318d1217b41f4869f0c92131a3afc6c90ebd4cbe1e9867c866305fc198532da61e1eba995c13903994ca633285d70d294c9e3368ba8a64b1a2435186a50c7e165434a531b8656191498d532390161d2e3fe874aa6430b3c194531f83e614ca98ec43f0a1d4c6e196859b0d294c6634487a10f461b2c36287f910161a4c2ca869ea62f1a242f782530d42169c40587d58ffa1f5298ac68b02fe0cb2989c2a70bde0d8c35093118eae4c3e4048806a61b175c34c530b82620c02984c6ad086d0ec61ba83b0a60f136c1f0839308194c1603e80830591) (ReplayFast.packedGroup 6 0x1e4192867f0ac60114a3e834100ee0ba403c8325008a51f429191f927fa19fc2b1806b279a16cc28d869b11fe1d4c4cb469b8b9e01d426880790cca1a1c15f8639087a1a6c40087fb0fc61ff43df87b10a6207cc9f788188e53010402186a19952348c1758d6a866b09c4022947d1b520cd439487c70d3a01ac00e807904360d5c8969211241617bc34391a30cda083c3508997100e173c9a547c78e520114a3e806b003a01e410d912d00d601e400e821b0f8e482e45a88b91203173c33193d88f8f1a1c02080430f8e237448082dd0cda0c0c18a9313111146ae020804318751f1e9eb880f0fc61f1c33485ef2346083c8d59209069e235a8d1c8ff0cc64e5a394c72900d601e400e821b225a0114a3e93212345165e3398596a34701ac03c801d0436010c022890f118a26844d68357126614742f58671041e482c8d182570a564e8ca28854c8e5301dc03a81dd29010d861b094090e515206020804329021a9c44e548180d601e400e821b225a0104021941f0d4e2374107914303ae2082a0fc04100861a9c464534f8082010c35388ec866b09c4022947d00d6007403c821b225a47fc19a5311a6220d928ffc07705d201e4192806b00f2007410d866523fe22d49a788b8a3ff199434393970cda0c5c98991ff041e22229cbc8ff12024d3e2e793d8866b01dc03a81dd066947e603b82e900f20c94035801d0436243c46289a1081326b416683170a3a17ac338820f23f20c342b187410a9a1d843e5433580d601e400e821b225a01dc17483251b520cd4990890f06ae231420489aca6430d54a4151f784ae4e8a34bc6870d2d259e12b9320866b01e4022947d00ea36a415f896727fa17d4a4183350c710d0645a889f0a5a216a19ac019003e0d0419a91f68683010401f8019003e06dc1a091f78b8610541fa496792ce2682896c57d290144a62eb93d9132d411e2be85f30c69259e03a8079057e010c4628897054e07cc8db47ed88ce13a426447d78d2a4e5ca0f47858fc61e123e2c4e90d3d1ef6402875f06c509c6138865b0cba411c2b1804528fa267c02080431122242429688e7060619ec243452d83e614b2391c1f30e451d4e10783171a6d09c6022947d133e411c3a982711122158c29689088ea72244022947d133e07cc138c8e704e201040218753035a0c1a3a9c271208e011402080430cf6121c32f81ad06091cfe17386608e7b0b74165892f0e5b1a3412b83288813083c18b91f686171cfca49427180860c2c8e6804528fa267c82385630e5a224418589090a5a239c03a807900ee15f403d934f0ba617e428e8041008636a43e294850c721024497868d04aa514c3a4875310121d843dd871f0f5614c413886430e7a0c0c32f898f129e0fe424384c7097a134c4be473d912224bca29874d0fe61cf416a89a90ce20104035801f0086011403d83150cf60c3c24387bd08e244b44be83ad091e44a23e2c04528fa267c82385630e5a224418589090a5a239c2e9857d135214746d487c50e6f010402186a785ba0d3c182452d8ba6147433382cd062e14c417687bf0fc61cda185c72d112217e4823857d13520114a3e899f00ee01d4020804300f201ec6d481f311ce24249a7830b0c7214b418182dd0d0224bca29874910121ebc3de84b3087a1462296c9090cf60c5433888910a3a010401f8045081224bc34682d528a61d243a688090fe61d5c3f684870f7a11941b0865304d214b4727440980ea0064035825d053a170c20b80c88617411c2be89a9008a51f44cf872d112207cc47389090ce2174c2fc85630a3a01040218da90c5e0c2c18182dd125e1a3412a94530e9e1d4c3f187610f8e1f5c40987c50d6626e42f386a728e6169c268838f07be102421889668f8b2244484892f28a61d4c3b087ab0e9e1f8c3eb82550d1a17e413f85c306b20f7c9fe85a70bd2259c27d898f283225f2185c077121226a42b18041003601ac02283150cf60c2c296848708e225f40a388510272075c829430b83e6239c2e9851d0f7a45ec152890900ee006c035827f0b86050c1ef830b125e09549d1921306c10c2e338803f05ba4f4433089b908ca1a242f383610eba1d6c3f187f30f8e1f5c3f6854d0b4e194c133830b1c451ef60eb88508e47199c28e85d3054e094c298826d0f7a1fcc391472da08e15f44d488c10bd6158c022947d133e14744848671041e15343e287f30e5a2244a3fc2a728fd524e1668317061952462dc8638a91f197c243548d8e5e1d3aa45c8090e5152260f98d22a90f089c6a54cc7998e01a2056c069198e02b2a42c043008a4742a41c5f50d6547e60218045234247f429591f8a90317cc2ad5047808a51f44cf807700ea006c035867d10a207740eb89090286411c09c84bd12f9484e99e8756a08f010c022905d20a614ac82351ab8a3a010c02291ab0a9a14ac909547f84a609e2a3ec5210b0a14f2a3dc07500f20afaa3cc1d7233951de25e84a8a8eb1f8c3df4d339ad234cc1348c7aa8e7179c2a546d18fe21b44034478d8f1a01a2a23c069288e07d2349c6630b9e147418181ef0d2614c2a38c7bd0fe61ffaa37c28304391e663cc86f98fea1be2a36c68f28d951360b7944c8fd71ff43f586528d271ef43f987ff0d251b4e36980688ddf1fdc377546d89fa51946e14d4180d2029c663c6db0d9d321602a805100a6)) (q (ReplayFast.packedGroup 6 0x1a4a986c68d28694c1e345939ea08f1a1c9e94c8580a252124b3c021208d2026343931a8ffb1a24989453d8a4214f2276c4ed26610cc634683308fef17a4983454d8a3e15323fac05719091fce34689668fe3012ca3447ef8a3e51ca3f6c05528dd1fa6124944c8fc71a243f647e18d1a50e23edc68b28311f6601d94328fa31a1c98647cf82ce0c920a2c05302891ede34487b68f8309149ab47b981e20b22196c68d065914be28e852e8a97147c2a541f7807607da0fcc03b03f107d601d81f4870300f41c0437f807a0dfa1c1c03d070502ae01b80aa814f00dc05340a9806e02a209fc04b027d04f6025813c8277012c09d41218072048205cc049017102f602480bc8177012405d40bf809202fa109c04d042508560268214842301341084125807204921c2c03d070907ee01d81fa824700e4091411f8072047a1cbc04f072d0e660278398872b013c1ca439b809e0e6a390c7fd0e411dee3fe877a8dab202436a47ad90121f02383c8090e0d005e3ed80168ed71f6c3b547158fb61c5236fc7db0dbd1e3e3ed87ce8dd71f6c37547758fb61e3a3b4c7db0ee91b063f886c08ec31fc43b4471b8fe21c6a37ec7f10df91bc63f886f08e831d843a047398ec21ce2393c7610e4d1c363b0870c8f2f1ee43cb47818f721e02385c7b90e151e7e3f193fe8edf1f8c3f0436f8fe60dba39ac7f30e691d563aa876e8f231d543cf47778eaa1e423b3c7550eed1d8e3d687d08e671eb4399471d8f5a1c7238bc7ad0e2d1c663fb87668d7f1fd435f46d78fea1c62329c7ef0ca51b563f486528b4f1f642d3436f8ec60dba034c6d700d11b3e36a80688d9b1b3c03446c38d9a01a200bc6c3002d1b063608016a7db1a249f643298d1a0ca2195c68d06550cbe346832e8d331a1c34c44cb8d16132a267c68b099d131e34584c689931a2c26444cd8d161332298c51d0a6114ce28e8532a72f01449cb546380a6518aa41c68f29055036028940ca7fb1a3c9fe53af80aa4eba9cac23b27294f3e29093cea723015c9c853e580a64f92279c5ed09e54e3e348938e8763015c1d8537d80ae4df29c0c23b27014e1612093848437015410d421d80aa087210fc055043d088e02a8222875b015c1d643ab80ae0eaa1d4c05707510ebe02b83ae8d6b1a3c35a46b38d1e1aca35bc68f0d6d1ac634786b08d731a3c35c422180aa0882101c04304050d36348834c83db149c0f643798a4a0de2065c0510195033e02880ce8ac3148c2b0414780a6051a0a5c053029505260298148819b014406640c780a2031a064c051019102c601f80b08287014c0a1453f8a4214fa2a1c5210a85157e291855e8abb148c2ae455b8a46156a2acc5230ab1080602182008413010c104420580860812103c043040d0e36022838c868b1a441a243478d220d1a1a4c69106910d2e348834aa6531a1c99445418a4215022a2c5210a8950260289408a6971a1c9a5520b8d0e482a3fdc0430ff551f62ed947ca79b01549e6549b951a52660eb93eaa92f4edc5bf46bf8d7e005aa4ac35d24a55216063809b290302742e1411d80d2047437786cea44b4894305921ca8c33e040dd911e94db518415682b314d9518658d82a715b50dde1d6852506ee198208cc6610232508223bc5bd04c60984330847708f200d2a28d1712572143495f54218b7a16ec05193bea83f47a4913830920f1504e8b8927b06be49128ddc03100520fd28d0c3170a5a07cc8dd8549234115362f3854ca81303b420b9397813a03229a7c05100aa0a729a5c68b0d1a2f7a997c5850cf94c862e981f304d94a6627284d71489482e3458689188547fe2fb85230afa50828fcc057095d470628e851f188946ae1f0843f081d468e94c835f233944b67b08275242114f6997853ca25312f43405047805a0fcca30501d88e2121a762c16902ce1a02420c67d0cfe20ae0b98324900f11fc33047fb80e2009410247d7a0463b14202901c8f8f130c33e47498a3e17ac33887488f7f504c3fd4749841e1532392c5ef0d2b1a1c3eb451b8cc6173c19ac6870d2909c6291912c80d701ac022947d00ee01d401f804304e2248447f88831082514c3a488090eae077419a427184e201ac343807700ea00fc02185cf0cc6077434a87f90ff620243fe87490eb2146c3929453066a20aa392c86910320b54195817f10f9146e01f804310c6209419ac1d7066a0d9c1348e5880d71cdc138806b0a364f449a78687008a51f446b86630b9e1a543fc8809100e01dc03c83250cfe4f5c2be88dc8a370ba428d872506a23652392c51b0a4609c433282e900d60114a3e807700f24f4419290468a370ba403b80790a360d4419287be8d371f8c392451b84e20ba4035807700f20c943e3807705d201e4192804528fa146c47f83172505146e03593d100ee0ba403c832504e20114a3e869b0cfe15f428d469b80ee0ba403c83250d351f1e1a98665008a51f43e39047a08e26848948882a08f146c34d47c78bf215f42ad8283208d146e33285cf27b2010c444851b272d1efe02080430ea7472c80582eb24f51a6e021890f112e146e18b81f323810cd60eb913280d70cd403583551b4d0d060eb8d1880d70cd41a0806b0e6e2272035c06b00f24f34291941f0a363534107834f11b9146e2918d392356083c46e4341866a148c138804528fa36a48ff807705d2) (q (ReplayFast.packedGroup 6 0x3efa155c7ab0f521d7c40193350fa229ea0bec34f2a5505e613b82ab02f205f4208868703ae2c3c3e893eb0ff2200c40293f10d8e1d7c28a8513266a0d941b383c3062a0c6c0b082b105ae190c26383e527a22c2216bd3f10daa0b5c2338b47069e4c2a16bd3f1098e16841f283ed05ae25144a4931a961f2c3c555946f15791b5616582dd0b42119c5a345a1898e16841f286d50ce62ff2a08c643098e0f945554b0f8f4a1ea4a2d8803097e18fc3228665157a29ec09c834f05ba04c41808315061d12fea538aaa88234f4427d81d708222c3c584843f0a2a1ec49e393f9292e53e2208c1d709f64fac20894f90c862ad40eb93eb1556529ca089518882311c43d387ab0f524fc43c2870d10061ebc25f8513016e12cc0e894e707d217c420854978c86529a5fac5fb0ac125de0d0834c855709dc5fa952527e21ebc3d5875f0e1a075c28981cd039e145425983c3009604d409c80d9097225dc3ce93d10d024e4c589831505560da25fac4fb2a46132c9f887af0f52200c9e881d70a2a12fc21f9497161112fe3488bf512c6529c3328b4105ba12faaa2c33b0cc112fe23884bf225212f4330935d0cfa1484a55554387ca505a5d4cba9039955069ed85c2aa7f0cd4a9ec731266554ee9db8bbeaa730b54a8a549b8bfa526aa9bc5a1098d54d61a6953383420d12a98c4c709920f940bf8bbea9f3548c26354db897a11c44d89129097e19f4a7c856329b63132a97c20f04f1536ea55851f2626148425394daaa5b147c3389456aa570b741a353578be24d5aa94c131090d549e1318348aa4b132c26483e508ce2ff2a91c3e907ca2fd2a90c6650d2d09ee05b85f104f5547e36a87f8aa3b1b44374551b841e4842a8cc0b70be246aaa01c1390ce6500aa8bc2d5065554569a4832aa98705a40a4549787d202dc26581cf17531c343d546538e72194a5c8c23f04412e260b5848696ff16942674af1854e0d8a56ad3990995281e03e846284ef525c13b86bc8e0f0b741804277940e2e6c26c8baf15aa075c5bf83e504ee190ca6184c684ef17541f284d90d0e529ca5188010ff2200c5c894250e0e4fc43638471097a131ca0b8515095612a4324864d16e210fc099838f27e62e240e88af1074e2ea42f5879f04ee153aa89c1650285544637786ccaa1f18142e1550d866e0d62a85c2dd0cc152a61a5825d06b91e363c6845295ab1344a5485010a062e6c5bf8baf097a11c45d893b70baa503c56a83a70bfa1564256855f0ac62e8c33194a7100251d4297837b090e533609694ccaa13198c19a54a9a9522ebaa62c09b019d52a6a5484fb298a2e42a83c26129ff098c16254c597362dfca6194aea953281c0eb84d117122a343e888030d8e145421f8b7ea94b0d6496a549b874e10c2a4bcb9b140e52a4a4d94c5294a54145d894ff172219aca4b9332a98b5294a6255058bf61ac2a81c5d706694c6698c84c70b321674a80c3350e621a7aa6ec57b0cfd526ea6e8a071736526c28094ff88e252a41d38a0729f212f48948691095a2dc40b3817f0286043c676549b975e13eca4d8b90a9fb4c3c263859d0d3d53ee2b1867ca9f3148c1d38471225212f4a6d54ef8ac60e3c2ac455f8af6157a9e7c7a90991157e2ac855f0b5217fc9e794ef043553de3988334a9eb17fc2ac54f383ce0802a78c5dd0b8553be0f1853ea9db0b3ca7454eb86e20ea2a39d473100553a619a941b0655539e1c781330959539612f80c1053d46368ca918d080a3c4aa6ecb890a06537427f54e388e21982a6fc241043553765cd83e929ba2ebca548a0729be128434785230cfa1a0433085630b0615ec5d185cf0cc60cd440087f928ea4fc4297941706f62dc424382dd29c305b419254dfa95217ec34784d10a4615642bd8ba30b9e198c19a87f927e2131c23294db22515376a5485fb0936156433d9128a9b719842568111299153663b08384a9af4f1c26354a99736535c50394a529522ea49d58bb1292e503aa6bca07294a52a4a6254d586fe1d5403454d383ae533e8cc918d091e417a29ec58b0a7912fe25f8087010a020423887c726ce0f54a6754d18132031aa67c487095a53360848142a997043ca64c1670285525ea4b8baea98b2dfc5c48459087e4beaa55c24d0b2552a6a548bb109a22ea4a078baf10164fe4a5554a9a98a2e445d78a07293752a4a4d8af0a98b281ca628baea98f0d3c1a554c5973613ec5c483e903ae530ca0b8b7127a22bc49f58a8ca9871ea440194aaa9834c143e4c24906491e1e1f484670f861f249e387870f2e133c20881c5092d52fe367871d042152f614f82a104b6087a249c4930f2a1e92a5dc25d068952e604c80cea96f468c937412f825e0c02a5ac02d018d13062608680a81b0264a0654b381320322a58c4b30d0952be1f287daa92f5294a4b54ad8c061ac2a55c7d1151952a6a5293d117362dc4233817f09924d249cc8808a94f175419a47f7887e1fdaa52c4d109ca138c5d893ab1711528e2ea946f29434e6419a549f81da0332a4ec7850f4d52160dd8514a8e71b1c287546f88ce51a61f284c6a89b075c28954398496164aa1ac3e9098d50ce0878142a8330f9426553ff8baa4f629e9c4af095211e40a153ab8c021ac29cfc0eb01994d5e129879e886716dc219533186e20eb298dc6bf0d854c4e34493aa815b00dc05646938d0e) (ReplayFast.packedGroup 6 0xab426048ab879e0eba454d26f24da141c933470f8eaa1bda260c4c109a6136c58644c19622135458540ad8c0e4eac05694312b9e0acc15694ad2756130497d8a6309aa299a260d5cf05660ab4a5693ab2bb902b6ae782b3056e0ad415694ad27565414aed80ad09820764af0823f049a0914912870f0fb34bec30593028e1f013428592fd23ba0784535803b0ad61594a2444c185660ab4aef40adabb6573c15694ad27561f640569195233a4d942228507115222b48cc83db0cf6130404440adabb6573c15982b7056a0ab435885b3295a4eaca8281d703b2578438792fb25861114225844f115602b40da8eac8e1f1224347850b0a124ae497c81730e1d1f66aed95cf05660ab435885b3295a4eac24495050d1e01f4aef81d703b25784aee92fb2572142497c870f8f8247741108325243a0ba417d82f103c219843ec902709321c3c85e86f90fe157861af92930a16468aaefd1952bbb111453155dba75657663038458aba3021c03f8460a8970f64a2555cfa756181c22c94ad2b9e5742aebc10f28c55746a5695d12bab4554ae9c1ad24895746ae7926f0a16499aae7c6070581573607c8461010e0b1aae5d33527ce57262e495c78cca0cd2ae2c76f0eb9570e118803b0096054c9c955c182b603fc247813e88fb11f433055bf829e03fc0e5811f2b6e02eaadec2a3058556ee073957eab73022c05e55b78de21ba2adac539071956ce08a8660ab6303fc08f55af897a0eb2370c06500c2019c0fa87170dea1b84ad6c1210016029aad4c06500c2003400895a8ab571b7405355a9814e569ea8c811eab4b079410155a38202047a055d5932b2e02aaad0c419094e0ea2acfc7f12b3b1becacdc6ef023d566638b86f4ab230234ac855978db61b9aacac1212abe04f2ac9c08d0179564605d95910dcd1c0e0838187027a1bf438155918db602a2ac7c09301ce0322a0ed30f267a5072323c68d0c8e1e7c3a7880f2839191e323864f2b1b4eccac5d323065156261218204aabb4f6caae558782620c041829585848a080aac1c2cd062e0bb2ac0c1bf02a255d408386e90dfa04f2a02c045280955fe04980b0aafb0b14243464b8c960ca2abdcd910a0e362aabcc107027555de06b80d5229955d604880baaae7038c06c8efea4af0f0c1de92569fa700e401e803b1fa555c6149835caadf17bc12b8694aadb0f0c6e8556b9b7e351c2a48ddcaad31b3c3b18576a6630f2499855678cca2d32a9fc66d2a7d4cb60eb86a5265a1452ab2c69105ba0d2c2de8660aac719cc09c81d1080a125aa9dc16502914fae07480cc82f305e461f817927d654ec40593f92a615586090955f8dde1beaaaec5fd0b85556e0e28f04aab31cd41775557869a0b940a5554f8fa24f9c99a53eb82f230fc13b817927d654c63e88ac6a7d705e4aa786ad03ae20143af9531266a4fac5a88b152aab0974155554f83ae4f4458a93eb158d55361199392aa77539c620553182f22b1aa95c0a72a331b7c379551784ba0d32a08d39328211e663cc84b8a9b704e43399552a8231e7425c4bf18cd64cca188c5d50d310b5e087814682f30c440bc82d717de05fca0b84c90b4a16741f486490ca2119c1978c231862509c27d88130d3e314a16bc17905ae314c35e85030a021a44a6d42d782f2075c18882d702ee3034a578c3109f6308c22c843f0a2a1ed43c2951906a609748ba81ad069105e60bc941104ee54e45f8953b0f6d50460bc83112a620b5c321846702fe2f4c5df84fb294e1efca9544bf8c9216742634179862209dc0bc87b710164fe43e89411097d0c4613b954f0f560c445f7817f284e545a188d3f10f5e553c3d4954d0622075c28a86bd0d5a1eac38687a528b609dc606843f184613ec61881390ce607340bb817d16c2554e18b82cd061d5546129827a92ef09744bb94baaa9f1ea440187ab284e553caa387d1153954e60bf9538aa9f1ea40bc954d9022539aaa5c81110064c924a2c63f06690c463d488030f56509c1888c53128a2fc4aa3c17f101125160bc8c5286234fc43d787a528b60c44aa3894502fe2fbc5e981d7177e144ca5184b30c7e19143408277062a552609c830e928b1eac13b94270e1a552416a9539065e30c42d281d702722512aa4cbd303ae4caaaa3d3f10f5e13eca95954704ed5496a928bc8aa5705fca955547a7e21ebc3d594272a8e545c5f75547aa7254ae5e481d70a2a549621f8bbe86231e943ca945b0f4e5094a9284ff0c0209dc0bc8c3108ce04e43398497092a0e3c25993d116361a0433e83150ac60c443a4820b0ac23132a92c7a70f0a13ec9e881792a33308c58d95191819548e1aa86b2a9f307bc1bd8544a9cf1edc13b54a98bfa0e9c2ac538f83e6199c298531b8b4a0cba5d4c5ef0d492d060f982ec961f173c2eb8ace928b2ea4265417984ee05e40eb8c0f07ca168426384cb0c8605dca5388050ebe4cd45b186d5869e0b74a54817c8b431754208c7a910061a62155c34f271d05e613b81790d5a075c15582d702ee05f420884fb161e1f44402875f266a2ce4a378b468823075ca7c86430d2e200c40286c70ebe145499a8b39087e2d0216bd525099613eca9142ab83ae1eac9f8870d0ebe1ebc99a85130a2a0f0c1558177039a04e416b42ab82fa0aaa16bc1cd026a04dc25c879b0dde048c16b90d1034e3ea216bc19b032a)))) (q (q (ReplayFast.packedGroup 6 0x5b2601f80ef01115b1e20b84210b855b161eb8462ad87180435c56c189f64fcaa0ec25528395afe27d93aaa87b19b418b943d27650a2e212842d0b850a06140828b0b855af6376811ead77123c09e56b981e6025c05856b782020bac0904215809a0eec2a486cf0e3a0852b5ac03b02aa012c1e3954cad67109c9cb56b188560ea2b57c02b018d5ab611381e103f15aae12682450a7d5aa621594b2ad4f11c425e8486ab3f053c07f81c72b3d5a961e4842b29d54d0607c9340ad470a1410e802b01955a8601e83bf27255a7e04880b8ad3b354c1af8d6aad3702649df5699891e0354ac04ce399c6143467055bd80a201b4ade4c9381aa324ab4bc60b1a115a560ad8d0cad27053cb48c0ff02755a163b787a6ad035a046db83bd1ba1521eb4294871a5d004600881f49967057c0ab8cb2ad1f039c04980c6ad1b036cb45c08f014d562629085272b115a2607280d719255a1e6c4850d1b195a16119822d1a395a0e01e803b1a495a061e283c11b59511e0f09446acff1004b23567dacfa1b32636c0db01c631b2ad6c6d10d9a1b7437795acacfb1bbc092567b81aa1b4437480bb037606fc81e5679807200f46554ca38b6616ec2188ca3196959de3798120aceb0bf4b2256739ba214346ee4d4bace6358c1148d4aace708dc1168d34acb30f34b2c4dd99bb237242848dcc9bb314342858dd8ace332cc2868caeacdf1bfc09e4ca38a4632e46578ca51946182c6568c1f8806152460f566d81a64e4ab22c5210a4e5912b35c52b1a0159a60a8813caccf196c2918525095a12ac20c83aaaccb148c293821eacc7148429382470409598620f958eacbf134c23384c8acbb148429194ab28725902b2dc7630d9d5966291852509360eb2185c6710e92083c18556579bbe37542868d18acab0f441c656539a5e32e41758d7caca30f44b24564f8a42148c03980710b2559366be835f1ac5592e690852b1ae159260798462ac8f03cc22d5645848a0812b21c6670a560bb2b20cd191afe0d7c6b3563f849a0c92b1ec0850106164ab1dc7ab284e0caab1cc3d90c5e03e4230536d80964db477256378b5216c414f563589721da43ce536d99363264027804d1ede3c9c9b685550cfa19fc24f95daa96307ac173536d809a3c9c0278f6f19363264a58821f005e07ac252936d028d52c60278f6f010e020ca588f7b093e0eb40188146a9630134793823f048252c2b19c47108ea051ab18c76b0f3912962528660a6db0214041936cac5f08fc10f54df83c608021a2c2e304c20d128e3c56129be1562745ce8b238e09a4920562d81d25342b15c5750ec61bd2b14c467099d589e1228208ac4b1bac38246538cd6119c98c463d83e6194a31dc63d0b5218ea9ccc335273250d2b11d50327764f0ab10c44507d2178c2e4833510021fe4401878527e21b1c20794850995587e26f81d72c3b04e482d561b82ce0522b0cc8010ede1832b0bc07d028558561d384a88f8b19ac3e25613a7f20cd2b08c3e10819583e2b1860cac1b509c40993b2ac1715942ef93c2ac130b840858304a89b1364a265607a766167c1945605856609b29e1c5cd2785580e2bc85f30c65194eac182cd0ca558061238208abff0f541c655fd84aa5632afdc57b0d0510462089434892b191431f864328b61e5418784952bf30c542598680a9f31dfc34d83fd29f209b23c0c7810fc957de1598362abeb17842e595f388961832af8c255065157be0f1821aa9ff197c8d194ff069557b609c905ea78b158c9e293b2abd714e424355e987b21182af3c1712bcb03dc0ee55e3a61e4eca3e5c2e1024e0c02189c7cb0e820c4aaf0c59100d60222aefc45908c603b421d55dd85d607d2aedc1672ba7051cae7c11302221982399c7330d85512607f8120a44b15842c951a385c609841a548a9876a0db408f870f06fd1f6606d803702ae049437986df2726000c05447338dae084413980c68dc7036c01b804b01fe1b4a30cc16f01d2501221cc6230c32170a219c43308711306027804b21690ae62fd86b8815b1b3c39982b8815702ac0568607275652b422c919d0c0e4bec286930109820b0493746b786fe1d5437144c18fb219ec8d140ad815a1adc15693ab295a130235bc0ab0c0e22a422286b7295a489235bc8a9080202b4a828607075e1adc23080f901da497c2058f3a8d6f22a4222860724ce4bac2058f750d6e0b02454c6071152112ca5694490582499aa24d3ab08b148960408087058e4554933850907ae49b2585c0f908c522a6055860711522c2c2858509295a51249128081010e0f5c1639266a8930b049365225a756489493380f308c1489607892249617455407894ad244922a605586071152076c22891551cb246540698f130d6e4eacae648a98c0e2c2c4544ead827600441084b0ba95a0b0235bc603050e1ada454c0ab0c0e39ec8aa81d70a161424933926d07ae564479d80ed27561182055c0ad2a0a576c9d594ad1152020406880f501de03a41d79449088a112c05595cf161502ae7bf926f1d5a0ab4159808d0155573e15695d2a8934bec7ba926725d60ab42058b0b9616137c4ee48a9915250c60b881dca44b0b1c1248b11849619fa381c4d50e052c3615980a6915352b49d595db0c0e2c444548b0d055a4bec581c44508962c0a588c2c70492092c3424b0dabb652b49d580ad1152) (ReplayFast.packedGroup 6 0x53cb8540b59cda3f9407e80230036047c05a80d100c2036c06f80d3228e48f479583d92e4a022491f816506de099c91d436fa0f21bdc135c7912e59099e01481898836032205ace6d01fa3f9408f86f30dbe1bb438086f92dca02d48d780392bd600a4011801b005e00c46a88d531aaa1b4c1d997332e0e5b3c1df83b9247248ec1c682c50a6a573c3309079022a43a4b95808f23d2029c0f0826b04ce005c1f183fd29f21df43a7836f08d211b409f93a303115c1e7f296e501fa57ac369811f0dda1be491f97110766354c6aa83b5077a48ec91e97252b9e451c83c867b2e0d5cce07e811f0de61b7c6a98d550152023c87495b3822e56cab97c3db2e5d5c9e06f970cadcb00bcb725721809e1b4ab72c04f009a48ecb9591e8816b02d4ae0d72320f108166a98d550cc102d67f28d531aaa02d491d8205247257040a783bf247e006c07e8031077a48f4b729241079e5c948a3972726ce5674b90572783820ef491e8061029e03b40798f2b1cda0234acd86e70df602ec26d96e0ae4b05c407b96f2ae4305c48a381732e0f0f3c09980fd00625c1c920849b075a5ac42aa8f2b283e5c7409d570782660704b70813b09124e14a0f55c1805e570410055e981a21b4aae0cfe5016a48ec0a7804b007257ac014801b05d20b84a2483010de64e4c0689367016205bc73680db228d55f60148023003600bcabe42058052008c00d802f0a720b14b838204816b3f9401895e92b8248fc05a92392b6b0f54ada40b5891e053c02580392bd603f4014802f06da5c84a2482e9040a14a41c187650e321dc437c80b50d995c86247804b2bd603f401486ed0de61dc437c9393016b0e54b5d80d1080202d4b9055c1abd257047f2802f07b65c9491c96cd2e665c9ab66c1330046006c01780d1011205cc0b8941f228e086c06a96ccae6714a41b6814f009600e4af5973180d21d541c155e987720ed491f9725247157067f2814f009600e4af595c1247e0f6cb92923906da57a424892412e6201a43aa97330a520e0ab99c02f2e4f5c9c10257318046006c068808902e2451c06d80e301aa39b491e8f2b083e591aaf4c36d07b6012caf580fd0046006c09f86ff0ed24e4c1ca80d1080202240b8914701c648f4af4862b24895c9e17080290046006c0178d531aaa0b143305725805e14e410282e10cf60c02ae0c14f01fa00bcae086fb0dde5c9c91c85392e4a0812b93d5c10df61bbc0a79727289214a41748204abd7354c6aa810b2bd5313e627813aae4f0db4b9395c0ae5f05c4b6455ebabd65cbc1708300ae5f00bcaf59227046246bc11591e9044a081410f95eb244e08e42bd9242abd757ac9218233235e00bc1128201005e57ac9218233235e008c00d8029058a354c6aa96ec915322a491f55eb8046006c0178029058a08946a98d5502523f94b97923b2e5647a411391af2dda19ecaf58204ae5f5c8c83c867b247e123c33d923f00ce018c07e879b8972566c3cd572d891e12e2b95c555043d5ca61e783acae4f1bec38c8382ae4b0ba409056cdad9a3caab91cd531aaa573ab90c0c91e555c7e10f91e8ae3b06fc0dd9079021e43a2b8dc0df07f602a2b8cc08f01515c3e27d96c2ae0b0edc1ca56f9849a0222454c8a902e25be4874970520f25c3c0e29717ae263caab8ac1712e2703a40ee570f91525c3c06880f701d203bc91e8f2b1cda5c4cac88401080e13fc920571387f65c462409238ae1f50c44545691829e5674b48570d835639b2b84c23f06495c1645481711aa63554ae956f9832a22a2b6cc08d01a602eab66c293246d55fe2c285db0c6922a645484831fc922a68a3957f2d9a4904b7c8481247213fcb8290e92db222a483c923d037e107c79557059aa635540dc90792e0705a4ae948a9833e5b64736907907f606fc07f88a91e5610ac91d557fa28e5be424184811fca48e4abf9703247a0ef4b82867924895c16913970528265c24b8686d3047219d4921570d81fa03fc0a39078ae13354c6aa804b2ba641e2b82c16902e641e4913804b01fe1b4c08f86ed0df20c6cb485703a28e55fc2418fe5090248e423d96f92e0a5c0c83c804b01fe047c37686f92d22047c37780391aa63554b84867b0cf2490c1e086d3044a08cc8d796ed10815c269139413063619d436683c124855c168a3957f090248e42418fe508f65be46a98d55006203f408f86ed0dca1be4b8292412dca48ec02783b50da65c24b48970bab9e41e2b84c2251aa6355418d922702e60c94b83c2e10cc15c1601883d71aa63554ae790790fe2136c248923b0752106c79596d1017643a4046819f1cd955fe06880db01aa39b4abf8f2aae0705a40a356f9829a5be2b80c6bb29055bfe33d867528255bf6200841b24760db42488394adf7091c9b356cd837a0704b6656f982ae05447f290792def04240a356cda0f25b34874485790b2215c04456f58de20492b3fc0d50dd206ecb3f9574ade7006c0118088ade3079c17356ef8032008404456ed85e61982b75c3d72dd303dc22d56e786e60e32b72c3d70832126c1d456e3809e0db4a6a536987b24da2b70c1c12cd15b7e1b8933107525b762fe855aadb7055cad14097812a025c2e156d9893a5b32b6bc407038602eab6ac23b29bd5b4e20280baada30714aba46d380721b4ab67c03902b60f0c36956cd82d20b5ab65c4710961)) (q (ReplayFast.packedGroup 6 0x564e0699592ae87090c101557781b255daab9c0e52ae52c3e2e48b0e8a9b19a42a647f1829e1fc23f7c6690fdd1fb611e87ecabdf08ecaf7536d80924db2a75c3c929d54e560f19394a7230f249c8538180864e02b06d60d27450286ad980a1031d5d060df81c11e895cfe15687bd2b915bf617096fcae7b53dc9ee573ba67a0ca2b9cc5950b365632a1dc24928755cde12182c8ae6b090c100563182aa0db424783832c6212e224cc499028d5cce1e58419075d5cbe02581550da15cb69938202ae57003c05e429584be0a54a405727880e072c05f572581da107ca5957238bee18dcb90c5af086d5c7e30284348ec300f43b086d100120dfab8ec0eb29a15c462dc85c1087556a6ad486e0ae1b0bac092570b8522170ab83c1bb2d3d4d061259340adff028404f85c2adfb0b7c01a56e5893613fab6ec03304055b3620f96bd81da116ab58c5d507ca0ff2b48c6bb27f9542e348950aacff0b7c17093daacd306340c593beabd70a040758c84aba30f841fe55c1a7761842acdc2ad0c1d313e1e583aa85435b440838c4e85330a842dc8298a6874cac3868813268556069df83710cc20b8c01a52f581d252ca976cf7725ea10149764d5581fe5a42454c14f2b611df625381468ee71b6cb8c42058bb614fa085d59b0ee502d6ae08d531aaa02d40a7810b1fc902d61028489016a22a2381c3a92dba0eb208bc08d0e0502d608b8205091a4904247923b006202d404384890752106491e83c32d623cac200877d009604ccaf580fd038a55d437486fd0da204ec01d91af048a08eca0f4205840a451c05a91e9810620ae03f81dc8e07034c054447d86da5c12102c47d022f43a408b8115040915fe1e0939288fb03f40dc96690df61bfc377876908fa3cac381923d0afe0184ac091e9105648e2ac0c0b500fe021c22d51e9883e5bf4920457f8e0648f4025815101fa06e4b3486ff08fa3cac37d86ef016a021caf58031105648e401e9393076a0f0491d924308360eac2bf95d090571214b6d8fe48e07012c0a880fd037259a437f95eb01c6143491f9711091700f41de939288fb0354ac0840101fa06e4b3486ff0dd602d403f808700620e74920848b24760ea424d923f0a1a11f2245c07f010e062423ec45b24790f8e1b683b506fd0e7604880d502a206e43819580816b04a405a436f879a02220c4c0912da50506047803701c605440dc804b0d861b3428586f90e021b6c09d813d030e0614b4680a908ce514ca179468816b57ac07e802300363f9405a924307c60dbc91f83c723d205040c48165073a48f407b808907965c8491d439da3d206240b28141016a490c1b7923f078e0f8c7f295eb01fa008c00d86d3023e013c02480030de648ec79586df01d202241e492392e365c320c4c36f247e451c0c4850d247906268f4810f036e3f940a080b524860dbc91f83c707c657ac07e802901e61b4c0278049247606247954141828248ec06891e9016a490c1b7923f078e0f8c7f280fd0046006c1ce808902ca451c07180d501b61e6c91e8f2b1cda122cb309240873b0e740428141247602d4921836f247e0f1c1f18fe501fa00bc1e8923906da5af43b8847d10560e6223ec0291fca0f8c1b7923f016a490c1e391e9021e43a40a0923b06da11f473680d109164904b308f2b01aa07748a3447d81a2034cad18f2b0dda03243b88401083e0e542459240873b48f407180df2e1a451a0a0c0d123d200a4b3f81412de60f2c1ce923d019211f2b3fc36f247e00c4b3f91470a1a035491e8f2b0796106c1d4567f806247a4b3f924101a20dbc91f81652de60f2c283923cacff129c3be51e9816a490c1b7923f078e0f8c7f295eb01fa00c483c804b0da647a4244848d091e490491d877d8efa0f2c91e80df01b239b479594f98856563a8f4c3c70f3520ae2a385492e3d1df61d484192d6248f423ec0d91e550dbe05a924308fa48f41e2836f228e038c3be923b079a0f8c7f280392bd600c441583a9080253e483c810f21d247a479580492e3a5474aba54f981c657ac07e804b0da520ae24d882aa3d3451c215882b8a16490223ec77d247600a423e80ed031111f61b7877d24760f8c05a9243228e3cac06a80491fca0f3423e90e9228e03540248fe5007257ac0db84812cfe48e41e086d088fb57ac07e8d531aaa045436983c108fa48e23bec3e3016a490c7f295eb01fa013c1dd882b247a0f5c3be907902d257a4b79477d9fca0dbc8a3882b247a0f5c1f180fd0046006c01791e90efa0344b668089027605cc37d92270dde048417482eb040246ba3bec36f228e20ac91e91e91fca02d492183bb009e0f8c01c95eb0ef947a601481c12e3a49047958d51883e03b4064482b816a490c1dd804f06de451c1f18fe52bd603f407186d28efb1b0c37c80fd0276013caf580b524860eec1f18fe500724e4c37980fd02420ba418b882b244d0dbe1f180b524863f941b7923d2e4641e40259727078a57ac07e86d28d6f023cb8d446d811e037c663971a87c73f940a795c086df0f5cb92426787f61adcb8d40b59fca008c05a826702ae056c8a3972f247d099e05a802304ce48fcb9796fe84cf0dbc91c83d5016a5b947f295eb01fa00c413396cf247a59442c2838c84cf099c05a436f9fca03f408f86f3016a5b94af596a104cf076c0d59146816b3f946a98d55016a) (q (ReplayFast.packedGroup 6 0xb22c29d51911514eee9dd97d0b0a302640c744f989f24fb2b7cc40521792f461ec96f8978f2f44b5f8bc6b09f3dfc0df90c6a94b1a74a52584d8bda1f12c25c4dd0cd65002c24d3f90d31611e23884bd09555cfe18b973ea88f1f4454d445f89ae132c22f87b69d5b140421841e9847a07a413e821a8e37089ca2346fd8dfa1c6c75640b9811a02e2c22c3d3008a0144075943a8e0b0b941a6411d82b6040408e4017802e1c140c2584382620c12c20c315307960fe06f96ceb07b0d3c0988706aa1f0974a87583b88ce139ca1a58398a6251c6a38851ab06f0efc1e196b0b06b03fc36957b5af6a514abc8c3e50f3d4fd634893f4ae4f0364b93465389ae194a9c7c5c92f2112662e9938e8227044c24c461980a21862399c04d0e6559ee024967aab03015cac047818f020f941ff583382ae1b4aa9bc2d52a6e47da35ac6b126de1ad2ae8c43f2ba160c63d8850eb05f506c8fb582d8bc61114306582b8bbe18329c6c68f0cc212c49c6982982d2609eae78142ab2b03fcaca58258e961cb29fbc5cb27ed608e454900aa8d7516ca355821a8e20cd2c0fc3710719133e3a593c7099d60762fb8434b037111430858198896172c30857a38bc21832b08c5cb155955062228c0ca63710fcb08420d841a5e8a3e6c5f72a81133e98d84ce8e231c443e6581787ca4c5a598c44b166160565228139184d604e9c884acb0230f1c368580fa84e204c3a887a908ce13a434f859d099d60362fc829cb017170414e580989ae51a298ec4e1263915762f9855cb00f5ce4a7b580585aa0cbac01c11102956006194941b066915e62f98578ae7b1784b9e57ff86e25c7abfec5c906694e9e28f85eb274d5fee1249386aa3f1474a8f851aaab355643ff560d84aa5832a9bc20f0e9a516c18654ef87c21834a77840ca8af1ffc3fc945727e254dabfcd5cf029515e62ed8578afef0904110558d8bde095cac6460f8552183a2bcc5790c695ece1f497b2afeb1acc35a97f38c0213fa993c5db264d581e987933d2c0d1c9612a85d70e495a8e11e96a2afe35f3c04457efadfe06dabf6c0e90191079e0f386608e3f507438f57eb85ee19822d1c74b0b461f52a97c253054e54baba8c5d72ea15bde9f38af082c7058cb7b57e9a29241ec0df8f2caaa30a9caa857e7841e153a9d8c5cd27615f962f793b2a8d71d3440696069b0351ac6c053f58bf24fd2bf1c5d729ed5f8611e82beafbf1a3c30193f4afbb4f9c1b257dba5863d5c0e5909eafb31ab41a657d785ba0d3ca5d57a981fe053cbd451c7aeda471aa5dc35329755f562fd8558aee30ab4bb857d38ede1ed2be8c2ad0bca1842be7c045008615121b4c1d706d15f360eb8364a7c30ab42f293e0af3b175ca8182a704a65e7440057cbab7606dabe4c6970e731ce440257c78bf20d72be2c2a50c6d165e34382d50b2d5f0e99e85a28c9f0b7423b94c68b47168c32783288db31afc36c57c18ac65efa38cc7190f155efe18a8682870314ac1c054c785ba531abdec5370bb955263399548af770c5cafb57b98ce2152abdbc31706c55ed6a0d9502af6717c43cf57b1862e0bbabd7c05500ae1582bd6c08704392b864e782a713c529ee57082a714f52c5656382a716295eae16e9516abef540c9f395f6af53558409d466f8a3e19ba39fc03100661cfabd3c4412ba15e962e9852eaf47005c37f57a18b4a0cb2bcfc35f22dd5e7634d826e8cdf19bca2b579b8bf6156a986c17f26195e661598366af2f096c10c81ecaf2b0fdc308579383863cb2bc8c5cb0b8e3022bc7c031031d5e36ad9818eaf1716bc31b5789810601f415f5787a2a2432c0e3904aaf0b092415f57839d6a072c7c257819e0e072c829577f9e06413c0e5916c87eb0dcc1fa577d94aa5dee15689e4ae835d0484d81c31dad5d060e081bf1ea542468489161209a072c7805091ae8242440e18ed4a7ef178c9fb577983863b4abbbd2311e6e53240df9084aeeb0d4cbb9c25d0691545e1a99516825f53240978142aee31794307576f8af6156abb6c057074a00d2bb5c2432ec11eb63d687dcaed3092c164576781f20b22bb2d38d28c612c22f4c5cd04dd13be2f4839309de153abb1c2a32ec303ac16446a389ee1a8aa6bc4f126651f163e2846709d2535c405575f82ce051abaec5630c1d5d6e336930f267a4ecc2cf93a28a63173c3318530ab371794acd4ad587ca2b5428d5753aea60cd2bacd1a304054c86153825326415d5e18b9272aeab095c28d9753a8364e8aba8c3350ff24cf433693a30b3e53dab9dc7f90b3e5ceaba7d3290e622ea2ba6c727100953dea7b93b2aac70b3caf844f589ea558aaf0c58f2bc15576291955ca627147c98940a18b7e0282b9ec5c92e791e6e0ad879aadc70ed4b714215845a0852adec0712b791e1e29186608823135420844ef89de1e1a23bc69108ed0dde02b8376a60f0f94983560d8cda5832b18c3b92c61566e2e4959a854307141504141820e05029a1c4f726855d2e27b932a8dc70544371562189c65882ba4c5fb238d5d1e2f093dc893305a424c570d82b25c32b5bc1592d6d062606c8188ada70364b6956d781b25b5ab6fc3c92dbd5aee0aa96baad4703acb51574582ae047aac8c0d32b2118661268618abbb08c4aee417989a205e2b9bc4e50f6d55f60789736825704acabe56038bb6580aad0c3cb2b41) (ReplayFast.packedGroup 6 0x6846358cdf01be0472ac2c1290a421494039838ca8e309142938521040526be2e7836f8cc651c2094c36f02520bee17c964482530dbc18a852102522e9c4d7811b05f62d6c1668c4b0cca5f241774dc787820f1c6d8412986de04a431a8dc706de04a431a8de58cb662d231ac16d310d04a6ac298b31a3a04a4c4f85490a462eb428285ab1bca16cc1248635062a196c62885cf0cc619e4190848716be046cc6541298b6616ac2828de5049218dc03c8071010e0dbc2918525135e0eac20d8128b167148c293962eb13f36ac2958d269b8f14142d58de50b6618d4c51863301f20924a258521319205ccc59944086df56146f286070b7a197429089af02da59d41b78325044a08fc0cd834b3176361c69187110cca14ac5d38ad32f6a2f9a1b7c36f318d1c466c38d231a720f0429596ad0e2215da4d7d8c906df379428285b30b5619e41b783d70c650dbe0b995851bca14142d985ab0a46149c29286790c6618d412480f9043e5bccb77806b006a0dbc4d78d4d0a92371aac2c5051bd219e42828d930cb6627a463c913135e083c4634de58a4e1484ac286bd1bc963361249766b1970b34aac58b39bd236e42958d309bcb379428285211bd236e4698852b0cfa05cc1a08a4cacaf59ac68a4de58a0a14846f48db91a62359c2958c4905662b4a6efc5bd0cba62ca6b1c5b30b7a16ac15e829d01da18e2282cd630b7a16cc2918527049a087cc6696570c5e0a7407693550b1e19dc33d98cb2cce377c68c85091bca107c28258cb82ce5bcca645657b19a19dc33d96573196633e0b7942ab19b19dc33d85230a4252acc56944b26aa595a6b1c67706ba369a697c5b30b5618dc6b185210a4e01fc07982031a5d632e2d985ab0c6e19dc31c58c98cb6121a6c4cc671b0e0fec6c458c78cb654a2c62cc5b19e609a467758c383666292c03c35f300e33bac60c241043962fe1db86d2b17b19741a881a5060562ee29098bb16c935ce2908d73317762c46914d738a424ca43fc8d23267a07ccab18be69a6b35cc1af8d5b0a9234d26b9cd370a9235cac5ccd1f0a563562c5bc5230a4a127c1d6533784725a0cb35815d1a3a0134c5b8d291a4e038c2a49336b16f14ac0f08dad1b56038c10a4d1d9a3a14ac69e45178ac61a0c29098a9149a10f428b84d91871145e29084b30a2e1ec49fc950315a50d06a158340b16b19e424347bd8f7a146aba6d5032e9a4c82c59d669069559aeb358ceead0f5a1c67c4d2f9a5e09a463b58b1989607cc56e5821b04214bac57d3f90a3562b62908523010201fc2c958ab8bbe588ac54c1d714995936b268d148253066409481af2841628632e98a0b14f182c6b358a5ad3a33e2c51c5210a4e5d0ab4bcd152d2e33cac50c1310605627e0d98486b13b1a041ed9438ad37043cb4d589b87b6164a6b7cd6f1aae0d7c67e58998a42148c03f84570b25625e1eb8460b12b16c42dc8634a87f0f5ca1f5893a26639641349154b1230ab4929588fa4ce47741348ea4ae4316a4b90588d854e0acc45e5559aab20cd2c45c4bd0cf9622626c84cab10f0bec19258858b1e164404458839eea102c9754f7fa5f64bc42028f7eb103135421f9831b062525e9e393f9292e51a2c3fc5fb2f5d61f62fb85af082a18cabe8c3cd07ae10c2360c2ad0d825f42c3dc57d0ab15bee02196faa847094ca1149658cda524a4b1c96512c600d21b7c05706dd5e860eb9334ae575e849a6454f80d21b443b386e92e560e5a189c3130a9d52362f5948cb0f317bc34a5527818e5344a93587783763d72c07c4e908ce603c267832f1016167c34f5801859e1994c0058758c8a0cd2a9bc6712a6d5f1607582c6af871a3419a88010ff25f0cbe247d38a3a173c3e9851aa8e351c42995873900251d424c550984aa1a5634a95090c8a562aa84d3b30c7e1a522e8c5d12a1161c63d488110f56509c325548da3ee083ca468278b0df091c10155e385c609841a654078bde501cc3187570c7e578ac36cf4b22ce06fc84b586ba13e06fc7ab53c1a7e24c3c9e0580784d2316ab9dd1a32b0d192632886490c865ce4c03973b066961a602180410605571615989bc8d8357141b3405b8de21b0402d81208e37013438d5867a7ce5f32c32c7e12836146ac31d50327ce501a9abc51d26ad617ec2f8514b0c3496c29591b6afc303ac14297e09837138c60d585f8f7e146ac2ec5f70861616e1188530a9fb4fc4a7e53578ba64d5ac2cc1770da9615e39886a4b09b4f5c493464b8d4a4ccc2cf864aaf8b095cbd95789810a0772ab0c0ff029e5582b7bc5e10d49596e36393eea7774eeca53562189d651baaa5d6f72a05551e4019546a94310f4be25447af1250aaa14c3e930994fde2fa853ca66f596c2ba4bed88622fae1e683ac97b7075c2719336924f249c5ed4be9a7f2529a5dec1a7090d285e2ea86490c7e5284a344927924e2fb45de8a1709b22fac5f1d3b72a964ccc3d4864930112f1e3d887af278e4c3cc0486492665249e5de8a1709b2249c35d8beb17d2075ca23844b30ad2a6e3329620924f249c5f48bbd1536112c50b84d903ae0acc28a87b50f621dbc9e393f7295e2f1a493cbbd124a249c2fa853d17c661645f5453d8bb61614abf932f0a7a18cca14867eb0b3175450b81d709b2198cc2c94a3087e2f1ac2cc663066a615e3df8514af1b5bfcbc6585581ea))))) (q (q (q (ReplayFast.packedGroup 6 0xeb4c5b84a71b6214246d9490d8a42148c1d9890d0e3a36da486c3b31b8e0eec42cd8b71b551d0ec5182110612332c07a816503b908466558159045634940f082eb04221b5c3a1831e8f7b21646ac890d1a02244464780d30f7924464868d011b360a1ca23490d81aa038c6cd8db9191e36b444dc2870c620b0242cc0e101ba34043decc690e5306a46c3471d849618b42c9471182ae0482298c35f1ab114661bb8daa8a2f08ac1848210869b199c3328ad0868303540708c86834b014402a82a2825312f434141278a42049c5d38bb30682069469d85630cc604a4b208523175a244c34081710a2e2ec4c558a90868306946ca812717660694094867f034a348431785630a42049c5d386630b9e628c5b182a5121a24440948da71afe34c46a6851b1baa08c40f08801100a51d43af852f06ce0ef40ae80e30d9e1c74108827306820d5a0d2c521024e2e9c5d985190ac60d3428d880128ea14c40f781290cba2a442b38499164a0c0c0d298c28acf18b456c434d8a32049c2908ba7025219742938a9130de0bfc1a645198e52159c093890f1226377c0938bb30a422e9c2e78663066a20143af88030d8e04a42918bad0d0612cc2b28bb10ad21464240969d16c6628c5488d730e21159e0938523175a14845d387290aca2ec45d981290d0612cc48789130b66196c32e86550b56149428d8803100a1b1c3af85190ace4d4cc518d350c6e0f341d598b7036606d40d0841b0231159e0938523175a14845d387290aca2ec4094868309662ecc28d88030d8e20143af851903a6159c3188481036a2a44b2598073171159e0938523175a14845d38565176204a434184b30a36200c36388050ebe14640e985670b6616ac2928637054a2d8c3de8481188e4cda28cc5b30b561464a5083668e53049c5d981270a422e9c6c9851b100251d429881ef036614845d381290cba594c3498b2486830d3c1a045178b6616ac31c80f72bc10d36a448b2486832a440f98b24824f29bc39483410a2e24d4c5181290cba0d441818199035e049cc3485211b4e226c1439420868324d428b8729069a04a41a089ad1afd0d06697806f06822162697cd210b562d8c6b181290cfe261caf04d2182521484291989d0cfd2d8e2918527047a087a49ac729126a2d8c69083171af934865b185210e52145c49a98a3054a04a41b18d210eb235f4c5493f90a3662c25b1c7290a2e24d429081290d7a18b4341834f054a0d9c3ac93f916c60c5c67a8cad82e250aa5b1cb650a362d6a4d6c317069e2b9249ac7290a2e26b41a8489b934626ec49a889b16bf198cbda49adb14604a4c50451794de34dc65683590e52145c5378d37135a16f42d981291afa14842918527069e29fc5af8b5b040e146c400876f2c162d8c69788c7053a56ec0d698c49a5f34543418d2f286134de0948517135a16cc39485210b56158c69d8d370d0612cc35e8637087a360c1a78b5b0a36200c36385189b0734dc28b87291afb0d3c0eb89f69a6f1ca453781b306a204a432e8d370605355e092804f0776544269bc5bd0b66148c69b49ad8a2e2d942de85b314de1ca4291834f135a34de9a99454935b1ca428b8b65069e04a4c5e83591add145e09485210a4e0ba428b8c4b040e26b456e45179a6e34ec6ab85170d79355e69b8129062e35f228bcd3702521a0c2d985ab0c6e199416683170a2e146c3ff87352c8612046b845178252145a69dc1290cfd34de17496630252148418b8d211a6e2b4c4e998670a3534de0f998a92a9d3326c39851a995b16cc2de829b118e3692646c17f09b25452537c34d0e5232341a78a6f0a422c640948527040e26b45724c8d869a2c742908b190cc62c04bda8a6e988f0f34ad74ad9b15a5da2463c5230a4e1cae120821e8e53360c0948d6b118e0d6439587291bbd1cae094872b1ad6231c4768dde8e5719746b5852305fe0c049a9872a918f014c02a8cc88e575334664434d8a46149c1398223069a0d5c69d820f18a2148c293827304460d341ab8d3b0a42083c623975519590d361a688c731461cac10785230a42311c32e85bd069604a41a78b5f15b226b618b81f31a411cae32e85bd118e0d2c1a682a50a46149c13982230252148469b8317069e29fc5af8b5b16ca094c2f58279315e1caa463c5230a4e09cc11188c71a760cdc69c48c784e6148c463820f135a59a21a6c273025255ac1a6835d1ade355cb16827519190d3613985bd0cba0d741a6556b8a46149c139822306ba34ea664ccc9061234e2656c927041e2c02282c085010e0c92094d471025262cc282865d0a4632b46288481313e021404383d1079255acb22850d1a4e12140d69358ac8b59146dd4d279a4e3412c4fc129310f1484292838c995b14842928129195a0f4c1c64cad8a0a19f409485210a4a32b4ac2c3c9071955b6ab683c7078a3722ab6d56d1bb932b635e8cad2b0a0a9418a85230a421ef46235585825214142d985ab2f9218da656d8b30a0a55ac65686bd2b0a62cc2829471025216cc32e85ab2f9218dcb228249313e02142429359035a621ac4fc0450fd2621e2868d26af9314842929654ac8b37442a48d429a4f33c42a48d14995b04a42908525195a021c1c64cad82521484292838d28e2349c01d98b31a7e01342828dc5078e521c094865d010a0f441928dbb05d212149ac8cad036a) (ReplayFast.packedGroup 6 0xe521a0c3412b76318a62cc0db2db60196a8c971880170194240800a967f0edc9c9410387764e4a005c065126a1a0c00581031bba08b4c598d468ecf14842938d4b2e86521a081c00b0ece08b403297c902062cfc2868d42967f62cc341490d8a42149c1018d1e8ecf0194be496730205004e075890c80172cfc03297c92ada040c2918dd918ca31c40059331094e121466886e32ce1002e341831518ca316459f8c7100ca5f24ab68cab1b7e040c03297c91b92038c2908525071a12140428cb32ce21b3403486e3191e1b6c3b386d319a2338c005801305ae02a4244843f2e09319608180652f922cfc6e480e30d0655b42908525090a32ccb38838d079232ac647819f19c52cfe08181db0206143434180652f9255b459f8cab02be319401c80690f22324c25c4c6582060194be484852ce11dce3b986cc98b300e401d803718ca3162655d8b3188d324e244810302be0194be48dbb009e123c666816705ae33846478485195d2cfe59f8064991f04043694c8b886a13fa634c24d2809319662f967518c906260dd818898c7038406d8c6298ab1b541ac4c47809e013469f4c21844a4f34a434a6f81c6324a081ca6f00ca040cc438c1d810a5c4a081ca6f020606b46454a6f80ca040c63f85210a4a57fcbe484851a2a34241e28c9f2b76316c06f8c1d14de05640ad8cf5308a3432537ca6f19de1464678804d1a2a08cc01d86cd0dde3084ad18cd6984303ac4868cfc983b3424add8c5b01be327c68a83c514de33bc119803b00a201142d985ab2d2e18dcc62888d183a5a6c4d68cc0983b223462d8c9f19ae5a2c36e86d109025a52537d47114dd226e1269386872f50ec33f410380ca040c1cb80650a4214941c680812f111fb60a79594872f148c20093911a0a10141cb410380ca148429281030fda561468247ed80ca1484292965500ca148429295ff034e06ac05987ed01b2012402285210a4a0e34039808707a606540d6889b28412eb636f80a6967f148429295848fdb148429295851b75040e0328103072e069c49a97c91ba20eec1c78d9d195e16ec2d980b3086a19742918527175a1fb4b2298cf1aea628c694830305d62cfa5d6cdd1009202cc6ae9689046e29bc2408dc902b626b43698ccd01fa5322537c4810d0526be0b295e4935b053cc1a48c7a6aa261c0ee41058a42148c082466f81ee4d521cbd7c91a11041631794388207231c032843d0b760e3c2d980b3086a24d429085230a4e14941c680870206041460e41038a421494032843d0b760e3c2d980b3086a231c1c68087090a327c24089351a2a343462a80d90092148c29381031842041610f8d268207056c01c83b70cc6146c4d787ff04665b3c0348013020a040c3b383970cde5c1249ac5210a4a57fa463c0650b7602cc06c8049008a16f429085270a4a06ac2408195035a069c051838d00e6021c1ea8035113703f429085230a4e080c654889b1a565b3c10f9486913736346c982332d9d216611986d28e8737a4c538dd48e53198c2e798208a63565c053414d980a2f040bf8a2680cb019465581b31b0d04863188b0a80cb019449a8d71046a08c46ac98a31a49019603289351ae205640a68ccb01fe1ca409087430a611ca649a8d710a42149c1748a6e8a6303fc0258dad126a35c40ac80390a46149437686f30df24e4c1d99681076e36ac1d68489027e0c244638d3c829b24d46b8814d0de614c469296b719ba06846c34531926a35c40ac814d0de6046c32e8c4705d20c040908101034233720a6c0650e86053228cc23d050a4f320a6c0651b5a053449a8d7102b200e49c9804f1b5614641e683cf0d05146601c80651b5a053449a8d7102b24e4c0248c8f009e36ac2918525075662dc2158db10a0e36ca0a6c3b307860edc42c8db080cb24d46b88159023600e432e89ad00ca3374080814d05d20c0c09098a30de635642988c8f0092035c9c9835f1a0203dc0ee817102ca1462298c935023619740a68303314635646b885210a4e03b41af8d0103ba020c101414d926a35c40a68d010a62019466e889b191e0244394489b9b72226c6cd4729829a34040328cdd020224d46b88159175a048437686e501aa5c1c0dd8273017610046dc86312b99053649a8d710e5205345b18d3c8e53311c692806519ba040449a8d7102b22eb409086f30dbe35643948c6904d22ec2623c5210a4e081a5d8c08f01ba029a5d6c9351ae214842938a6f85d6081c692406580ca06546804065926a35c4291852706be36e46cd8d590c621fb469e806504e60b024d6c5210a46089411c82351b6e356431783d90b2524d66dc811b1bc9244604680a6921b0a1ca6847bdae5e1ba2388c1010e211d0e6d680d901be323cadd8c688a330ecc32e86550a4636c41dc96670a311c760df80b88427013411686cc829b0534a158315042305c4341414d81ea0194139824b1b7218b4163406580ca05340ae942b1a0101963de821100ca08acc51804d1a4a5a0c0f094be8423084418494cd1995019611585210a460ecc6dc890d19960c2438e890d1996019403083b31b6e5a041dd80f90c6236ac230936b0802106c6d98c8f039602fc37e86e884231d0c68098a304220c246658cab1a4a07840ac9679045601343de8db9121a1b0c36b82130ace36dc2a48dab12220f2c1e68dad0a1a36c2488c5230a4a)) (q (ReplayFast.packedGroup 6 0x23fa392c2530bde2454344851b0fa620043fc9475261e4f7cbce83f9263e232234ac4cb10921cdc34a885b116a228c3319751113d1a5648a88490e6e17542f787251106248412986948e4b245439b85d50cc61c94ab788688e4b198c28e85d50e4a23c43369817123d31c6331866518ad31b6b5388ae98cb19ac26e950098bf17ccc3d491590de317c02080430d4e24542eb825530f2132c4534c5f928e233442484cb0cca317c45a950303e61ffc39a9583113d317e33288492e9a24f262bc84911ad265e022947d04e2265a4c7c2cd107123eea0087312ff921f626b9871301121de2f093c2899723ec43b804500825a9c265804311fe242447c854328fa158c47a890510321784c25880f0ede57ca43bc8fb10ee263c43e8c571336317c46b84cb0e6e2484bad8c618ff21f4262fc4cb0bae4ca433287ff27b2516c4cb8965041609c262bc4cb008a0104b5380430a8651f42bd8979128e26942f3898b92aa262a43ec045133e51f44d8487790ee132c43e9747135b202c4ced3f90fa121f62e685e10cda010c022899f278a150a43bc4cb0bc2011402096a710ee21bc4aa887c931f0114441947d111525f602589ac92df15f433e48fb91f625bc28d890892df25bc405851b131e011402096a712fa4f1ca57894e92df132c02280412d4e267234fc5e112de1a7a4cec99d12df137426b896e933b1edc26548fb91f6267402280412d4e25bc265866d0ff24c3c26b9332933b132c33687f9261e264e26e933291f7011402096a70ff24fc447c88f5295e23ea444c88b04e222222a0c5db0a81260627494a292ab0f943e24849808601142ed85448997132c4aa84cb1326132c4dc84cb008a0104b538981107b1684a5748398a3a5162418d339295d20662e285cf0b925f3c4cd44cb90921344265883d008a0104b53883910a2132c41887d1103120c626588309093132c02280412d4e20e441e96911092214426985c90d3220c63fc93f128de20c248dc5c90d3123460e481c520b51ece78781c71d991e561fd81168997132c46893f309a24f4435d8353008a0104b53807500f625dc0bc865f08c6121c25981d700ee01d40ee8795129e112c8ba479580ee01d40ee899d0a261ecc3d88795292e500c47a48d1808a0104b5384cb27a21aec4be897903ae5f5c46895c9100a1d7c99a88f88997011402096a709961aec62b891b125e24ac2e4891f0d321fe49f894af1229315e265807700ea077402280412d4e006c00c818f03ae26740bf84d921a21ab486b499d803601dc0a3896f11f604e444286ad20a124de868955b20a1132ea56807700ea077400d804500825a9c0a3899d0996246c49b88f0933b01dc03a81dd0036051c4b788fb126f075caf644cb89a2132c2688936929308cc49fc3c10dc524de448953910c5132e0bf87e10ea21ea402280412d4e1324265846707ca24da442c4df2c3921c6b1d84c88b0f112c93344c1811a034c29880b888bb015402885c10b6e0a8a065c5db0b0e5fc204ec09d0982032c2ed8c5708ba42e40269073013a032c2ed938120d2319471883fb10e224fc134852b210a1894862445d809a41cc04e80cb0bb64e048348c651c6213041e586290c46607c84290c5215a09a429588848197012477084c108ba267486280cb129126764ce8c651c62318404e80491dc2013483982410a6a14dc856906907f621c413497c5210925266328e3112920fec8568481217e143484d81ad20b526766328e31009a41cc260938118d641a486280cb133a25242958c5f303e42b2635c241079e15542c94c65809256ec7704c5f87960f2485c83fb2159315e856888d8792607a22ed0b9085b03b422e409d80923b84026907318be0124770809d01da42e40738e3101d6421403f804d20e6130411095ef0aae155483490c50c6e09a444680cb98ae182c842409d898201348398cd500923b84630809d19a610b4642409d819600b4015809b013a4e0cbd683aa98c30124770804d20e6317e14990a498af181c026907300923b84142823d2f8911761e5841b08b92e8601b80492cd92e26aee95992d6d1db61759008896312c41a0876d036a33e23b6c1ab09630d04005837b0cb61db406e84b117122ef46794b8998ae2e2425881051741315e5c4810509621a0a5c4c4b10eda037c1a080d100160dec32d8d0917120772258c76d0962037c1a08c2b1a1112c60689431096130ae0b880d103b929be005837b0a563474b258309198912c61eb876d01ba034c1a080d118fe33cc258841f08c218c468c44b198e20d0408285191a4e34546828cc100160dec32d85210a46344425884911856628cb354a4980160decc64476d8682316c0d68c6686831db406d834101aa315c28c8c6118da041463b8c7118d6152400585210a46628c62f852b03aa29223b6c76d18ca29ba3b6c76d068204143418ba18cfa2d8e31898cc8edb03546328c991922002c1a08105192e149c2909743190214ac01f80d10a460f5c3b68c7d16c6320c2a48999287632241848ba08edb0f5c00580d518ca3264648836d0682041464b85270a425d0c640852b007e0184068805302d2022411e8c830a9232bc3b68382995f018402f87630ae532661a080d518ca0f2cb248631193131c620d8c70992719b416a980e98e3148c2928c4e98cb024c06880b0820b0f640824c6386da) (q (ReplayFast.packedGroup 6 0x2862dd80a0916b00f4b7148b180aa56f2457c4d726311d862e597a6803700641ed824b289d003e1fd87610dba02a4001800f0035229e0718b3e91470fec353489f8396053c07f84910dd659ba44ed3f90e960b3cae3859b0651225e280889180ae014c25e93b8911701b401080b0911316a42d7843490df123c9764869a16a101485c486380de218603681dc8fef52bca4e87f690b7043cb0b94d090a307845c4442f885e109c2e14849812203540de86ed0dca1c04aba84d5030d209624e94c2904303a49aa481990323a7c1dc8e9890330edc1e18e9a8fab138426a8a468fa700645e847cf877610223b9c0370ee51da60dc813c8dd71bac3b480bb001e0e523b6c0ff2d75171e2e385c917491d261b683b507051cf61de803d01c605743664737806e034c361472588e251da391c35f249104861eb81208d4f036cb8c469f877a0f1496d4695807200dc70346258bc61dbc3c2844129dd183e8bd835f250517160a8815d1da915061df837e8997059cc134409807655321cbc2e106090c2e0b2943280f3055409e407784be031405140758b321a62022c25d0535010e9f8933d2689010600c808928762c4201fc01901f24d041cb401f8bb6161429f401b807a0fec1de94d4803301d42658043008a0064451889f003622d42a285430bb6010442d88bd28a615ec3a788b90ede177c2e2401b80ea132c00c88a3113e007c33197b510b50066204801b0082007c12b881900321a6200dc01b00ea21a200ec2ad23e9006e03b84cb003e00fc03a801d00f20c2c49086630436102449585e52c46158cbcd801a8813132c01f807506d30d54b80430b80ee094c153801f0996007403c830b0032146c4cd821b11fe183c4cb401980321fe4402933d0ebe0ca41b182cb062a61a2185c253003e175c00c830b2bee0cd418a87f930d24cf416583288617007c2eb86450e5a509c402869880ef01dc02180450a8a176c153801f0bae01d449585e50b8a61243ef4077808601142a285db003e01dc18597b512090c2e02180450a86158c2a285db0c8a1cb43a7857b284a24143a489a480ef010c02285430ac60a9c185801e807f01d400f803f0996010c02288c51266225c1538077134221242a189b50ac60c2e2f285c52c461f7c322982480ef007c03a803f1266132c4629755121d01d639b80188083132cc4686951115007e00c804100861a9c03a892f121201e4265801d0436230401f89b90c1e26a4bcd857b04e2007c4d84075899623041538890803f132c46082ad0c0e132c03a8079058e267c2e3801f0ac6132c46097710fbe1f9c3a5875f00ee0c541b4885080ef132c46080190e7a61a200fc90900f2132c00e821b118200fc4dc979b1352159410791f2803724942b289208033006401f801f136a26e426588c500365724400876f2b36158c021804500ee150c4d04077807e132c46289b92b92200434d9321112d006603b8019003e1a5203bc019003e132cc46888a80330c2c2658851003201d4063801f00f20b1c00d80770082010c0ee81d71f72452477f93612246072c175904b0f9e4512185c01b06165724402875f06c60d9c18b81d710490c2e00d8665003e0c2c00f801b062e2412185c3630eb22fa44a3406ba4c61ab4925401b807e23b400d8821099601d400f88e3113a0ab403c82c700ee07740eb936109b2234a00dc4cb113a208400c8075018e007c47182ad00f20b1c01f88ed00ee006c79680b7119e5c3c0a3907b037e07748a4401f8616007c47386870996227401f88ed008a51f435d857d11ae01ac46e86630c4a17ac466886104a60a9cbce87d307f2496a185c01f0616132c44e803f11da1aeca3d8861054e49c2185c03f003e23b4265889d008601142b1830b11ae1aeca3d8861054e6182185c043008a150203dc08d1a81007e02280412d4e51f401f84cb00ee01d400e801f00f201ec10d832504e20eb434f830b121e1024a20430b80f21aec420856300f2132c00e821b008a51f430387250e46265c18588fe8e4b01e4265801d0436218c18588888d3f01e4265801d043609c4022947d008622d444f88b92342216a34ac4cb311a0ab442d460f84ae5232161c667168109e63b69278807f00fc13c84cb00ea010c03c82c3058e1a7c8db42c38c1e09e44d882ad0d2900fe307827913621a54156869f0c1e0b0c473803f11210b0e265807500f209e416386950c1e26c4c48869d0e6e0d5a01fc69f0c1e09e44d886950bde1a242658075007e011403c82530b9a07cc161899f24b639ec6b285c50fbe253c1fc87d48b8b010c02297cf0a861714bae469f84f21a7435e42798c1e1a5434f82530bde0a9c39297e5101e1cbc437827891075bd436e486f841609c44d4820f12111c96307866d12111a7e30788908d2b183c26588c08c1f132c392860f0ff24c3c45393df11e9183e39286950b92178428d869f101e1dbc2658043008a229c49e85430ac6183c437469f808a010434a97fd2d4e18fc34f47258d2a1784392984b0996010402296a7115e4f7c47c4725889617242658043008a203c405876f27f2183430885d10ac6150c45a82a911051a562658695117a17bc48a8041008a5a9c4c589788d2b212434a8c71122a132c02080450e4a22c44c08c6c8e4b1c94441851b0ff24c3c9ef88628e4b1a54638872518ae4ca43fc930f27be) (ReplayFast.packedGroup 6 0x2aec9f98a6915a22c3c25e86a50d3130be56889cb15120b546468ac28f7f14543df8698978f2b0cb488acf01562b4458786990ff230b454c8bc7151130b602189ca97e309cc5f8835517c2272a5f8c27329062b3c160989097c32aec339846702721324aa9873b278e52bc5544bc788ce1aec5678ad11396075cae584c994f20d3c4438b3f099205dc49e44c9910e2cfc2648471157513264e584eb03ae13243d5870d039a04e45444b4b86f6002a503c13908ce137c0e68709278e13224a8c07d06491fae166868b08ce04e43f5873b2aa5253671381bf1be1244e2f597e6918b07bc18a82fe870f0e1c26184868c8f178412a82b3283a1c7c32387dd2f2922be33682d52eb65ce41f6445f87ca117a442c085140d21de85e83fb1c691e5e0da81ad1cb2461c1fd91948ecb091c126830287df115c15e80c3025f222431c4017802e1e5c60883ef0eca52bc3d59427025e2fcc41ccbb328a62b723f1c66329451e5e00b83ef025e1d943cb87d10ff220f499e8bc328a62e0a3cbc83d155d1d960978017092f310c6038be10baa1a643fc933d173e514c56542d38b96112cc15412f87de125c00b847b08fe11c423a865f08ca1d944dd8c11099a310ca5787a70ede1e945d9920b05a62d941a7812f14b21404b0f42d3859a20e462582d328fa314462986bd0896177c2e58bc68ecb005c3b28c07173e175434c88050ebe1f8c5aa983d062a1e5a3f1c3170f2f5f3452347658eca0fbc00b8a29295e1ea440187d113a51d961f784d3002e11fc23881d70a0223d43b284cd110a46745c186bd294651f43318ba68ecb01b4037891303ba2212266c1ad032a24f21f7c01708e22e5400b8471185230041f289831866125c905847b08fe11943b28b4b0f2e1fe49f8933d099a05dc16783ef17ad1e5e23887d115811d962ea847108ca1994166876528ce1e5c617952d0ffe0cd23cbc2cd05d217f44628c2d0af65dbc3418543047e537a3b2c2cd0cca2304a534497802e11c424b8c01185230cc50b849708e2005c61484d9147d125e33980171766005c3398b9f09a6285c5c143efa8a62b02169d47d0af61e5a00bc01708e21194169863f0cda19ac5bb94a70ff24fc4c048b8c85a7005c16983ef08fe125ca9e851b0fa22b0ca3e8ac6892f11c426e84e514710fbe23f846509ae53f445787f90cc61f441f793b7155651f455443ef8fa21edc544947d15190b4e00b82d309ae172423294fd07db1fe434c42d3802e11ec9da85e10b92181c407876f0d7a19f42b1860d089621dc553401788e2119447c8497180a2ffc6608cb30f521f8c0bb87db07de0fb45f8880b0e96203423f947d181219aca7e87af12a6005c59d8b81059e0b465e0945315590b3e1a7893c802f05dc4a9894d12a23014905847f08e2119441c82d1059e0b4c35f8bc1002e1d9449e944d03ae15040d6850123053306232847108f623e424b8c0517fe19aca7e87dd181a178435e867d0ac64f0c55648f989ba135c613449788ca11c423d849711f251a448ac7a9128923e66138c3f0cd6172c2259401101e1dbcbd185630f2f1af433e449788ca11c49058cb30f5260246138bf1101611fca3e8c370f2e125c564874b08e2309c335899108ca2e7447c945316a62f7c4a394c7148a05dc0eb8914892f11c4613866b08ca317c1c7849708e260545ce4cb388e220445f888110f6e2e4a02dc2f90401001e134968c800b002400380050006016cad54caf85fe0b7c10d4c9981a65a2a64bc03701ba4e4a644c0e92d51320e06f971899034c443db4015800e0054b984c7f820e07140c34b0985660a9c5844c7d8a42198263bc94509ae4f3a352c8050ebe20043b782ad2b365f041b144bf89ae251499986a50f5212fa638c23930b531b633684bd225211c4c4583150ac60c3c099931297170f2c20d96bc86571944195494589ae2044b7b8803128a31b463893ed26661a9431f8595066a2e2c5d74c7189ae20445f84c6d89ae20443db494589ae20443db84d710221a94408880309ae16546368945266531b626b8811281e2eaa5c5cb9323fe2e2a38fc2550bc20acc38f85e898c7025c05847f386ce484c3f94c5787b2118a5f4c1d706cd2f8e345979097a316143194bc7ac1e19f25c4c03b007a14ce2e78532968309141924b3f869e2412588d80b2e3d14ce33185329373547405d49b586125ea24d8c0dd0452331c5d84019803250fa4d4c0192cd1269600c9884934300649fb453d803214f23e6c0190f99267e00c91c68c9f0064327499b80325db24cbc0192cfd262e00c96fc93030064a1d4979803256024a7c0192681251e00c9506927b0064a7f49338032557223bc01908ed046600c8118925f0064a2747e980321fa2495c01927b50b1600c82c4924b00649df492180324dc248fc01926cd00d600c8034811300640444915973a30f461385e726851c6e134871a921f3a3c13491ca921317d4be349058032377ca8548ff869e0bfa47cc51d0cce0b343f548f58cb6195cbfc405b8072016a478c5d52775229e02788a691db197cbb2471b80761c6a473c4d7178d238e26b8be2918b198c46247cf809e1f3a46ec6912a1d235e275940291a7053ca2448cf876a318a03bc3f300ed233606a970691930204c4c40b981a602e204ec04b01392316343951e91831a2ca2b48bd8d165eca45cc5cd2c09)))) (q (q (ReplayFast.packedGroup 6 0x341c20185ad0ee2218423e895b8cf233dc0ac8ca1036633ea430c6750cf2345c11c8cf688fb100c285847c8ee3037c62e81b519f511f61db804f0d861dc423e87f58902340a2d6c68f12b6135c4b5435b84d605ac6c38d131b9e370c02783b70cf235ec0ae86751bc608e40718483090232dc6da8c8f001e339c0cf8c7484d716fc2da843102d6195c25494651a26373c2868dda82d7195c2df85b51b36363c6d3816b00e60204042808707662ef41e49405086251b42ac9465009e376c6f181950356069c6738c75196e040406f815b0da608cc1168d2d26a635220b5cd8f0d1e28e46d2868f0d7a16d46c78da70fea16b431b85910afa19dc6cd86570b7e376c6b08d7b0786039411a816106b605940b5809d19aa32dc2438039266201a4218826b28d90d6e6b08d7b046a039434785bf0b6a1a4443080892d9203a463a8437192a00dc04683af00921b0ca3686e5080a02f4139835b1b451fd634785bf0b6a03d435e862d0d0605bc49087e904e2014c0288057086e51b4a3287f51bb6378c66a8549091e25d26d3c4c31b4e36942da86750cf2378c6bd8dab1b5a014c02a80572f5e33546a48dc30a920c244814dad925e36726d5cda51b4e368c34786910d7a367415d83569b4f363c3478a389b4b363c3478a391bcd363e0d6957b097a363a6cec68f0b6a16b435e86750c6d306e26c8c1a9b3706b46c54d879bae346c2858de688db0ef42364d83877a0db41334d0f9a26141c6874d7d81be1b0c36886e50dba5b6421f80a89ae701340248efc9ae3013c026913c9acb35946b88237045247f26b8cd6523ce08b49194d65845608e411a91f29ac708b411c91369ab3450411591629a9b0ef404682668aff08e42bf470f8e1e1d22251c4a311e9153e0248405076e153a6a3c8850285350e142823d043534fe17288ec9a7b0f949864d3b9e06433c0e2904e9a6f24dc0dd81b91db123463d988d1037206f477047b39a6e23443d94d379dce40cc0e590d69a6b023c0468ee69a4b3edc89f913d1a4a44ea697d853014d34ae7408f41251e4a249428d251ff134a6859908f1f2a42ac02783b51a4f05643694d25876a227a690d2d922223d8c0e2876c9a3f07146aa489f8816227a68ec07f06492c3e1bc898a880f3dfc20384031edd243e70084051d391e7e48792448c9b3ff47648fb31f3a3f840a98b0e87ff13541f287df0fba4f1c3bd8783282e0ffc260840e8be3175c129868707d217c4326879f0f4e2004a1a86432a0519363268641273134561c485429a1b0f44231449388ce124cc1d4d0584aa175cc3a832896ff05fc9f8933d16fe4c524d0c6bb134134061aa942c99fb19949ff4c9382fe324a3e9c16f01ee1f4a25dc4710976121a4c9c66b132500660288018913f034c44f4cf187a22c2a677c5bb0b6610d2671c099013e0a7a66eccdd078212049234cdd8dc6066c7f34cd7807256b2669c5392dba56d2668c53927013336087975e999703fcb704cc5875253ac23984869983123c659c0ff0f3532bebe98514985f57bc1208cae91a306ec4684c2d9dd6432c0df9036959f00ac5674c2983d6087a534c37714d20eb2609c15902ba3e125f8cedd1d623b6c02783b5191d2ad621f8ab4971f19b4334866b171d2f862869116978f14348134b3f81d60222587c30905412b4e8368f1f2266437c8eb969923c52b4629c96008f03172c22587812be92b3e01482e6959b01541208088958701444444abb84aa6012559d6a7111a1c92554c28524112a66a92844b088a2ed2523d0f5222e182c88f4a3fa38a09a47444a399472139426f84d9185128e651c8a4709a628fa51cc4dd09ae28e2544cf7501723a920d2c5b10b52069201dc03d007600dc72e430d8cda0c32270c4e509c213745154a79a8ce304a534c03100660b9a503c4e109ae139451649cb852250242e148ff8b32190c263434d95862b4400e8ad3128a1ea426b8c2f1532502c0bb88ff14f20b741a694c691ff007456984bf1016132633284c8910f25143d498088d4b1394b7b423f85be080a00ec23f15321a9400e8a7905ba0aac1a6c34f04c2561a00ec4ef14d2272c0eb8ad1003a0d34264875906ce0ab435d8ace8d4b007435686a489df08fc54c825d06a62a244e584ef15a2075c1a6933509921d62277c2ab14f108fe561801d15a21aec5878699185a1fe200ec23f2d7e2acc56189cb003a29a49e88a9902fe13bc3d88bdb155120261c784b3277113be3a593f910122b4211fcabb1586272c00e8a691512075c503817f27a22a6200eca8913962cfc55980b7003a2b341078887158619c427791291575007659f8273285a23fc1aa823f00392cfe54496bf167d23fea16827311fe0d5259fcbf1158523fe54489cb11fe5afc5f08ac291ff272c9c0827315122acc11f80b708ca3d2418b8a7905ba23fa232c0cf019a00ac03f821a803b272c55980b704e62a24138801d159e0b0415692351e760c2406780cd211200a4b0b423f9512272c55980b704e61a3c4438acd0a4608fc1388acf05820ab426590891e7652e406690f501d206e48aa423f939608fc10d802b019e2b0c0eb8f1302de5114232401d84e609c456782c10039221e1398547041e2e4479394b9019e0334872802900fa03a40a19143037241d2264d3f90d2d119653c88870992119459f46a5ad222b3c6178a99178e) (q (ReplayFast.packedGroup 6 0x6fc8624d87931600d40f183049ae302340e181bf1c6135863038459043a5b0c35e441d8a123df210ec131012a06dc303845903520a94174841f083a1064a658d6100e6021c1d983d1090e04ac00b85590d5a2414015808b19c608746c386951ae24ddc7de8d8b9af604943799393192e035c6f64d8781c20acc6c34d618c0e06a40988095036e532c231806d01a20acc35e868f0d5a3584482808b1b0f3ffc7438d2f212d35ee0ad814f20b135de0a8815f1f2d35d60df8f90920b24140c74d61806256cc0958521071924161a282c512093516763808d1c39339e0df90a6812b181c22c8401110a04c4174819f2c92256c1d983cb07ae11d400b8601012a4eac359814309a2107c962823726da343c7e48ce71a5b035c7894d0fa6da0384683815712fa323c8224d079f663e74815901f2d323b2204ac60708b204c44ad80170c0259241e597d50cbe0c140cf84752ca212ec0798885054a051c9a980b12b765ae404a843b053a1ab415982ad137a24de0eb893699f70acc15682b5056e26f40eb826a99cf00e44be9033023a41625f8c03901c2055cb3d897d17e23b2a65cc2b3055a217a0d4c1310c0e06a43058cb919ce06b4985865f122249d2673ccb90352182c09882e919ce35d46bb8ff922ba055c09286f30dbe49d40d081b521ee3a04341800708f65fac8de4ce7997206a411b813105d2181c66a845919ce100468381a119f645947fe8e8521fa055c01c87110dda1bcc37286df02065a3494582a91716564c7a44cfb99ce181c442823705d21af43478683097a120423d96c500fe03b468780391a2e5fac689854319f6055c09286ef05660d342b6897d0d9a012476a4d178a4e16ac32e972d0605344e34795d29a1f329c7068ff72fd63f442a18d0b8a5609a41a64d07997249ec3038cd50f9632e435e86830fea5b1407692730d5a424415982ad1cfa130479e4d0389a660c2081c04f020533ee8ad8cc320992eb61e3812519ae1bcc0018bac99cf038406e8e48997306a4305813105d2181c65c8159024a1bcc36f8ce7032a06ac0d6930b0cbe24441598e891762440267bc60b2571339e65c835f035208dc3058ce71a12342c341848108f60adc9bd866112fa0b843fa905699cf32e40ac82e9024a1bcc36f835f0352181c66a8ce7034233dc72c90db01ba0accb454cf782b20ba409286f30dbe08dc30386bd0d061a3c24096c505660adc0768c751a6a029a63acc5b18ea333a673c60719aa32e41af81a90f96181c22c840102b20ba409286ed0dca08dc34187f509025b1415682b7199e03b4ac98f0299ab04c40da895b0cbe4c2a667ce231c9e330e1e0897c997703b46864cb986be06a430581310c0e32e40d6930b0cbe400c488c0f7122132e611b860b0c0e3f146508c9f0d06130c240847b2d8a59247e0866101a203b4703869507820b8475a87f5009202347c281530d9a2c3636d8b0c996f1ab48114c9d852657ba488c4631a1a244264ac6bd0d06131425e868f192a1ab464e95d31f0606f47cc4c9d996a06f464e4c9582923e4262ec7cb0fe906a609882e90352317464a91631ff6055c09286f30dbe0acc0d090fb176206d47414c9598ba06a40988c9505660d7c7e588a90de61b7c0d090d9176206d472b4cb1838a5a7a64ac1a9054a59341af905d1a2e31d6c14868298df142481686ad2061317693c81a92f3d25ae377873c92b75924b28891187ae121a430c65f28c6052c0a1952911da22149c88997086d1fd6a318682813f063c1aa8099013e0a7237ed38d0876052c22c905d218a3b8cb6b90ba835306b437e81a902620c1caf781ab0fea0a4c80488a90de61b7c15982b71d1a24447aa47f58262065480888a90ee31bcc36f82b31d262ec488646fd835a42740b2847d8f96050a0d4d83d08fa06a4940835506b209cc0988ffb11521bb4372929b0d5a4a5c10880f701d24a44b938f46842308440ee41a988fa0a946b282e902a61bf445486f50e8e0acc15b81a9063f0c2418f41a9a40e06a40c98e6921c6023c69746fd88fa054c1528d65307a04c47ef830905660ab415b9011201240c40d481931c3a3ec404780a70dba1bf41ac81c70d5a40b223ec13108fa32e465d8f9b02ca609a23ec2e908fa0adc15982e902b2049437986df0ee242740d481931c665a2c821477182ca04a40a445adab6e048a2bac1652e2511f615982b724f206a40c98e8321f65a2c08084038dba1bc4091426b9f9625f482e416b82d609ac20185090a1616b46e5440384d605ac6e78cb70a1a120c6ed426b8d1e09ac51c816b02ae373c2868ddb1b2206d40d08c7519ce0404ad388a3090236d2135c16b04d612242018dcf0a1a376c24f8cd51b2203fc0ab81a119ce56743b444038912055c284850b1b96127c6678ccb01fe56720b5c26b02d6361c6858d0f12b61dc46898d0b0b7e16d443084031986127ca328675086e12048c58d03001e56ec62e440390c2342c20183bd0fe9100e4be848319410d6e3f8955f115109ae135816b1b0e0d6c6858dbd080611f44b58c6f0aea325433c8d76992b08e433a8dd298df036c63781b51b1525ae0ab85ad890632c22bac04f0d1e1a4436787630d7a367433a86071ba615d42a48d9f1a8a0a0c1ab447d807200dc65881b118dd100e1da84811b5d0d6e13585bf0b6a10c4347835b14f212240b58d870a16) (ReplayFast.packedGroup 6 0x6a402c801d0cf200647e682f9054a0ba4201919f046e3c4c8998e593126035c04680a70dba1bc4389801102450066303801d07ae00640768462803300641748157024a1bcc36f8039043a03840d480592bb2007433c82f903421204209823726da4e4c1e091131d2e001c8e8441d88ce34f208ec2b30699006610e811d03520164aec801d02e619e420082f9026200640708f9d1fb63b2470f81bf011a09a4298421d836a016208ec0e103520164aec801d0cf2100417c813105d20474201821d0072055c09286ed0de61b940d08481082608dc9b6939307823d9c74b911303765b62209c157024a1bb437280e1080231ba201c17300330c8400c421d81c21004a65821d0902150c80c8fdb1a16387a08ec05302e60f5c079807b8642022200ed5d90352016417c813105d206d400e80d101da0474201869500f635ec6d28125046e1bb437986e50342351c0018d351b160f1c729407b8d2a3e147da8fc71c0e3f2c75a804b046609a41e3815500f5100e08e95d9003a03b4068806d00fe02040988059036a10040d482f105f20d3c17484030072055c09286ed0de61bbc372871503421074650823713724db420c86cd078e15b498090c30382104a20ec2e902ae049437686e50de600e420086070d7a1c6c3478601090e150cb53938f083a08dc08184bb0d720d541398077058a5e5c1bb84ef017e366a277c10311a2364477944bb846e18040ab8039080210f4152860709a210643568559297a29b434c88030d8e143c1e38bf100064e4a20ec6070d7a0ba40ab81250dda1b9420084bb0d5a0d541398077058a077cbcb8565083a02fc1598dff0dc23c7225dc1570ee20492209c2b3055a07ec05f8f1a88070474aec801d01da034403f80810c0e04c402c81b5080206a417882f9069e10f46a28609034212ec35e871b0d1e1804243803b0a865a9c32d84730bba100c277841908261c0c35c85c3051a0d52201c3c70782405a08ec01d01da034403e8607026201640da81a905e20be41748a6b0072331c0d0885d080608dc9b690db23320f1c08e4403a1b244c472b8f11020209a42018c98998f29ac01c801d01da034403e8607026201640da95d9080206a417882f905d2055c09286f30dbe068442e8cc7046e4db49c983c71d56478c003911a998f0ba4650c157024a1bb43728c6fa8c20ab405f8f8094d7007403e81a900b20bc40988a6b1942327ca7195d294d7007407680d100fa181c0988059036a576420081a905e20be40d0821d0976217638d812b2d4e051a38dd7c9052112ee11b8fb31c3e40ac7ed936d006e001c0af83c7198d0a4635e868f100d08767d88e1d1fb23b1c00381bb2b2e55d200ec60700b206d40d482f905d212ec6d783cb003a0a446bd8da5024a1bcc15b821c85230074aec81311b5e0f4424380170c02181c02c81a905f2150c2ee865b0cae06d401d83b309760d3c17480e102ae0494379871b083e5b1c35c829105660ab415a885d27251c6e1748157024a1bcc07083cb07661c6c11b810312fa4e4c0248edc8e370f2cbea83b3010e512c2b2c2e902ae049437686e501c2180420085650d720d54139841d017e0acc15a8dff1036335a2b2c601054a1ab4a5e8cfa803b06a402c82f91b5e0f442a18131036a00747da8e071f96342c7e0401d9b5e0f2c09883d1090e005cbea95d90c02181c02c81a905f2150c2ee938f0cb6195c0d081b500760ecc04384bb08020d3c21e84ef083e5b1c35c8291003a1c6c2b282b3055a29aa38dcc6f205113be6bb97d505d2351411b8d0f0e361ae41aa82b303ae13bc2b289cc8e37181c07082a509a21ab4a5e8b9114da1a6440186c70a1e1c6c025972f27261b743ce84b9091e3eb470a80071fa91c6e7018f870e363e226d7c60708c5369672b80dd1a5912ee098816708c60f4409584bb028d35160708f9b1c3a3f647638d4504d206fc298c5312db1351e200821d08321ecc05d8f0d1d9a5ad477d413f81fe04fa696d13120ba395c11782692b5225f210ecd7b007208dc08191891b62415202cc05901ee4d540d4401d8566007204ac049012a1ba437286d10e6e00f47094095aaea5b6470240598c0e06a409882e9012a06dc02c83d70902118c06880ed0cf2532c805821d22de08dc82f8cc3230d087601c8157258a049411b86f326da4e4c1e092ac80b30254303845902620ba402c821d1a5a3584a948d0d01a203b46a386951f9a36bc6d54d61a756005a6a3c0e1201600e40ab81250de64b1411b936d27260f1c95f4d2d826202540db94cb0351087602c8131012a181c22c82e9083e106410e8d470d2a3f348b78d2d1b5d351e070900b0072055c09286f3258a26e611b936d02064e4c1e392ee843b04c40db810f1a8d01660988095036e181c22c840103520ba410e86bd299635846d38da50d2a26e46d582371b5e018402c8d8a9b5f08dc6d78f0d1d9a36c61e3897c9b5f08dc0248d8b078e45aa6d6c08d1a5d36ae8cd919720ba3c4424681cb0fd926e634a8e071f963f247c28fc71d6a037404682372f06012c0aa83c71371369617480e105660ab415a97411b5600e40ab81250dda1bcc37280bf1eaa36947a84dab9d7613047074da781da0264a688d0d06a604ac0c74da5878e142404e93929b373db42848f6a9b2301240e181bf27260f1c85f441d9b1e10747bc4d8f8386))) (q (ReplayFast.packedGroup 6 0x2b2422f8adc851b04c466983050cb206a449a950b07aa0a94add828d0b2630a41c4829926de33da146c3d50af617fc44696e7244a170c14692a694c75414c3f84710cbe5e5c162807709fd1a4e32d8657012e5fba17bc69308f60bda2b0c60307fe0a742b095a485ef31bc0d682f68b075ffc4c542f7b07a007430382f71696214422c82ad1606160a428c6012a45193615982ad14c5183e1568a6085ef31bc003869307b6007415281310c0e13148948d8119f61974b81860f0c0652b43598481036a068427f8077161e34b456684ff0802134417b82b3056e21e44c5899706f210ac3268c9906be4d8c86d885122852c3e2318419082a01b4587460f803a60f43074d2d818603ea307c3590c1d33ee1ed87650f0e31f42c94cf798c6025c036898a998f0d5435997f30d6931be00e91290f961a4c2628147026231bc0d588c701d20344650c2b320163a3c84f8dad1ead32667fe90951d0a36b47a44c6f803a2fc61529412975b17fcbd74b4b86ae183a4dcc5ff2f5e0e8c4cb8eac8d2700743404583a5260d7c8ca401d800e19dc00e441dadfe262a00ec0070cea00720d4c5350bb9007600e86070dc61a3c0d482f70ee211c420e8a6d05660ab45308a67107a299220ec01d03520bdc371868f000e181c098877108e211d4239865b048e158c152860307fe0acc43c856104060d340f28693053a10745568ac915ae2afc2c0c2d32d0a52ba2b0c53703fa217401a441d8b0215ec2b085dd051633121ffd3810af64d4a0d4c6e30d1e60f49a580070ac604c430383030cba197ca94837b07aa0a3c30181a90b0616349c796e70bba170c12882b3069a14743948a9f155a2b245478ad707ca4e8c2ef93a48573055c6bd428f8c0e29b42e4869910021dfc15982ad14c2299c22596b08353181c00e81310606197c003952907aa0dec0d6865d0dc61a3cc1e81a90ac60a9430189b9111a5b9c2c985dd0ac2170c128828d051e0ae426883ff01f61164b8782b3069a1ca454f8aad15922afc20e89d094d73acc7cf81bf1f050ffe9c782730ac64da4b8f82b3069a1ca454f8aad15922adc225982d0bc60ffa4dcc65d054a15ec29a8389185221744c58891056621e643c8873112620f4440485d84be520414e46e38c0e1af2201c18f036d06a60038677035107ee057898a803319d400c41a9836a00760038675000e00660988011860e4c2c32f824719a654a2003c2a502620ba40d480110032001c52381fb003a182c8138ea50202037409186f30dbe33dcb4582f9311d00761748eaf2062037408081230de61b7cb45826923ca0be49624007800e00440d481310c0e007430581ad0e3619e484c9003256608dc1e3897d01a24d5200ec0070352006409882e90c0e100c07281fb035a19e438d9009003a1bcc36f86e3213a0ad44be4771aa522d2c330471b8d7a1a3c33c816f0d2a050a371c3c308923aa464191188ab3015c1e480888807006400881a902620ba488a90250202048c37986df03f63a8c06e968b256e09a417c91da83f706ac0034019832a001e00881a9054a04c4174800708064d940708019148e07ec0db82f909021dc43058237204e3a94970988f02ae1b8a0fdc01108060a9400c8a4726ca038400381a902620ba42ac860b046e409c277871125d61bcc38a871b05f2477442e90bd12fa15b415981fa90bb127cb0d471b8022100c67b8559836a4b1200cc01108064d9407081a9054a04c4174871b0ab2182c11b90271d4a055c09286f30e2a4ae417c91dd311e07ec00280188dc700141e08cd68ab34d94174855905f21b8a38dc011080606742ac46e381c23abc818815705660ad40028cd72b524792304cd370acb3bd40df90408a6330a49a98304897709141824403800e19e40d44007802206a4152813105d214c438d800726ca100c17c81a1148e1dc43058237204e3a9485e92f9078e1b8a201d365258a182c11b902725f20f1c42e40078e3614c400881a902620ba425d81b705f20bc400393890aca100c6968fca800f181c17480e10c12182c11b89b902ae049437986df000e25f41e3956d07820a4496e40079c5e419c0039040937308dc0708faf1c2e40847ca8fd7006e0f1cb9786dd000d1826304801d0de61b7c4dc850d1d52446400391e093734454751800723b512ee38d8531002204c40d084bb271245bc2b2c60b046e415c7288fc501ba25f225dc5650c1612ea42ec0e112fa426238dc531002206a4152813105d2181c370936501c21c6c0db8a4705f21dc43058237204e3a9497c988f02ae2eb23b8ceaf20621c4437986df000e479238dc0110c0e06a429886e1034233dc0d481a10c0e14c496286e182ce04c435e868f299606dc1788695028e538c5a596a68d2b04ac5a595ce8c13409428690288a63004429881b50ab333dc9624531802206a409886070c12182c11b81b50ab212ec82b93890a623f1225dc4bb2005156635e868f0ab1182600881a90262181c0da86bd0d1e18242acc1670ab211c4a94837b0016609a304c4030aca4e2415a826a8acb4adc28692bc8ab3059c0a382e102560dec00582908a630adc4be44ef807208dc07081571aad12ee11b80e1256636c484c441380aa361a201c0e101ca464a02cc6ad06b1004602c81ad0021087609288d302b6430a00ec12511a6056c86040198ada335a008c21d0262) (q (ReplayFast.packedGroup 6 0xb7c2a185dd04ce09f41418c290b861ae49be97d484cf181c16086bd0c061a3c01c827304ce018c9bc81250dda1bcc372858308861ab449b444380c62344848844304723bda2c1d3790c0e1af4bcd8583075e100449593091a0d160e03181250de61b7c37686e50b062334699858b2e323554225831b1e810a0612582490cfe181c240824b0486150c2ee81310c260b7c170865d0cb235d40d0807f036a08f4124822500e2021c16082e90d7a1fd425e860304ce0a1c14096b30d7134be7d78e051f56113c007454fa06643244da90cc84cf181c16086bd0c065e6c2ee82730a9e0ebc381837508020dac2e1827f1a5e3ea4708808f201e403422782669a5f24dc683ccd31a0e040409186ed0dca02fc43c8f5b1a6634a62258c589a0f341c697903c8a9f181c160854f09fe24acb8f454f8c0e0b0413984331a5231bc2a78cfb1f8a408c7ca8ec1203612441ce4d299a5234ae0eb87b29a5310cc6698cfb0b0604040918d290dda25f46aa8d2b0dca462c18488cd1e4536de6f58dfb198237da6dad0dd21e640dcb5a90ee9b674dbcb8583549b6335c437986df0152037c9179081136a47b26d7cdaf25fa0eec9754daf878a0edc9794da59e663ce45698ed29b37034c06f8f329b230f146c5c23912f9361e454812502b6420a2d6ce3b1be2382c73a8e73020202442d696d29b0308e40074d75848609241834d71915204940ac90769aaf1bb437986e50dbe5b646a3c441022d351619086829a7b382c69acdf11cf239d471380d915a5343eb4f95970896045a2a7ce051f063ebc7d28eb31f623eb47d080371a1e054c2a4854e9a6737bc6f989b51bd5160e6838d2f208640e481a903f02b2160a697c8d30dda1b9405c8ee9136a3bb2683cd071c41343e06980df1de9341e71c89b51c7933b667680db01c639d2676ce4701be453266ec92b267d0bde17b8eff01a6391a669ccd319da337267dc44b088a287a676c0df01b237b266ece5101a63c2a669c0db01c603546fc4c99a1b63c4c0e2905e98df234453547238e4648b2616d265020649725a5cf3b1cf6422406a808d037e02ec2008458961f45348a9904b15a70f144be4ac3817e02e42228e9094cf06fc0e08f3694c7452483d9251245208e466e8e6e90b303fc1e2885893733dd40df90bc90f300e47808f0b1d9a3c440ac804b11a608e41e29510888701246c78d71038606fc11c80bd2172110c9c9485182ba05447c647cf91a230b23c0d5772ae63cca349d14f1dfe391c7dc904b22a64dcc1e380d312f919369a890572d6a44aa30ccf7101723a7a30acd751d79184e1218249060512ee09884bb2615162e7678ee30f9e3b722c1c1250f9e1bca2a2ceff2096072c8a844cd837e41ea17bc0db01aa37c20fccd37185904767f990891cf634bc0468f3a813f439c87790e11f4643b481b8e3b009a08ac07f983e803b18542ca8612800f027c17b80070cf60074098811d197207e424396a7002e133466341f98c0e007417b811d013e06ac0d68007049a0a94098893508fe334ca8589110f3e0d54969844b0c1d047604f81ad05ee001c33d824d003a0a94098811d090e04ac32b865f0cb611cc00b8305118e20840368560823b027c0ca81ab035a0bdc003867b0646093400e81310c0e24d423f861919a6244418283970cb2047444884cb095a0dc414780771315047616f8147023a52b446384ff00da01dc4958582823b04742bd95ff111a26e414641df85660ab4533411da662231c28080f708660a32052ce591f9a34bc82f409f90f2001c00e85630c0e027c53685c9014a0d3c34c885110021dbcc16864c814b181c17b809f14da32e443c80a50cbe0c8c003824d0ac60a94098830503de60e408e858b0a6e07f404482c50d2602bc30081b708b21e0204fc0a508fe21e417b8475064611c40a384730cb6197c32b8007049a0074152813105d2181ca5684ff013e0be40da81a114c611cc238972900ee3f4c200865b0cae19ec12682a503be34b40fc94ab0bba01cc1d982c504b610bc569936d045e343c6c58fcc83f3162c2a28ac30111077e23984712e520f6423196cd0b2601b429481de813f180c35993d1060a0ffc04f81b72b76222c2b041df858a077c569822f03f21c54379821d1a0e3f3243cc01701490a3627e8a7918dd029617b80070cf60c8c00e9529126a0294347880705c20a34b5f828f028612b2147c3d506e222342bd83aa851b001c17b867b2a5224d4052868f100e0bc4a85801d0c0e0a34428828e8f03026407d428f8c0e1164a28428d8cf654a449a81310d1e201c178950b0c0652b427f828d036e06a4bc6428d926a04c44ad81a92b7633dc1b883730869029600382f70cf654a4147828d1122007417b80070cf654a449a88792a160dec098824d0ac60a946698305014a06dc3cf8177161e1ca41a6857b071230a45a540a585ee0c8c003824d0cf654a41ea889101120dec2b180a5015e262c1c482b3069a1ca45568ac90f022b72146c01d05ee001c33d9529126a21e4303828d051d31be978902f218e4c0497d83b719810a3e1bd828e90f30a9409882e905f20bc40da81a1100e32fc68d8c7b1a6633b40708711011e54aa146c67b2a52093449a950b06f6158c152813119a60c1414681b70f3e05dc5878729069a15ec1c48c2910f22d2e4c5809906b20a62587caad151e) (ReplayFast.packedGroup 6 0x48c37986df0ed600049334375802a06b4003844906ea491228bcf8b1f46071475b4375889200540d6930b05be1f2c0d58481000e04c433a84bd0fea145c33a8c2b0aae0c1c101852906e9155e7f5926524aa48bc63a908086eb19d461583751fe2382c7f18fe91f160f142c143758c0e0ba433a8c2b0d7a0c1c0b88d710de61dac2c3943101d2155c1ba95ef04e6110c39e82391e710dd60ac8d710dde35941ba92428aaf39e411c8d348a2f05c44154449802a06b40988607047703d46ba82c8814b3c4c72c808d014903060288b3e802b030433d80c10cf20054240800702620ba411d92671fe645540ab81250de61dac36f8e7b000349c492d83c507f60004b8d423b9fe6067cadd8a470202048c37686e524ce1e0452391551e7611140dd9574818300540038131018219d47f98015000e12040608675047604c4174844902ae049437986df0a2e4c2c18382df048e080c933852902ae0494379876b0cea39ec2ab925a8b0f39ac9158557877a0fec1c245178cea068493390f51cf6228c92d44498cea455211dc007036a49120a6d6ef01610306c1e80150902001c098823b19da0a041278157018206dc3e584491cf649c49339235029a496a224cced0502093cc288ced01f61122060c131000e120400a823b19da0a04127983d08f60684060424f9fd63fc47058fe30c263fa2060c28105d2181c0ab81250de61b7c2c380c11cf6291c04792672e36496a060c05105d20a040ab81250dea1d1c37686d719da1af46ce84bd098613141278d170112344cbf586610a8617740608d650a2e48bc840831f23d9030616f8c29043653d41c780c08a2f0b7c1748157024a1bd43a386ed0dae1bbc379803919da229c060821b06ea421c8f9831f24650dd601c83c512fa084c83740c180a209cc69686030182262c27f86b91b660a4c1ba91eb20fe48b428b91b0849f131425e8225049e357493292551a260f044be9080849f089403f84c5098612f41748157024a1bcc01c88a714d65fac3308883049e150c16f85dd04465d242ab8c8494d7149429183ad1ab5220e1128d132fd6093c149907b15a649422c3c28119da03ec2248e7b148e161c62c44498c0e1af425e84c3098a11241128d650b530154044444985d2055c09286f30dbe1bbc2d4873d022e2e8422492650782495239ecc871a2636922d4ce6b1cea37c473880490e790a06676914d2296462c8a28fb9271629ac723423b802a001c0da92450262001c2408015036a067cadd914726160b7c32e8659060e60f423d86070d7a317425e84c3098a08ec03f806d015e5cb44c585a90b5e16c41bc8fe50f020a041aa95ef1aca369483d90e9283e347a140c29d053e30a435683a30f9e099e67d923c847756ec3c082e90c0e02c401696ef044a08ec0ff87030bba318c300936f1fce07e401c8d7102ae33ec61686f2802b099c33d860704ce0a043dc8131002a06dc1649761110632540988679201532561748157024a1bcc64a86ed0dca181c33c82c104e64c1425e82d71eae110c5afcb5f01713256068867918f6120423d8131192a0c14c518660992b0bcc9b68e971d5e3a9473282330915220e13380150cf245c2133c60705021ee40988015036e0b240689761058209cc24082e9307a4c2c3e583070cb20b7c101852904ce19d48058c9502ae049437686e511063a3a64ad1651cb2465478981591513110c09247978c065e32133c27304ce1e5c9b68c9502ae049437686ef0dca330c441c8831512575c4dc4cc39d0a3a9474b8eaf04721cf264ad18b233e459472c9187232a08e4535c159001d099e30386bd097a1fd4133858b10a2383c53586150d5a5d02535d0030f2a3ae475f814d1d8d1e56222844b2b21099e3fa827304ce055c09286ed0dca1e544418a6b16be3dcc7a08f631dbe31d611c8cc296bf564c0df81c3080213fc85c4a6b82ae049437686e501723d3a441c157024a110c0ab81250de61dac227844b070a3d323cace8902ae049437686e50f2a063c04588791bfe37ac6c88df290f306fcb6b8e310d5a38aa3cac157024a1bb43728273088a3a1c05f82831a65099e8c5887904ce1e54221919320ae362c8ae479591520494609904c88871bb437986e50dbe351cac942679cae392411c8c74802b181c14097610f720b04098834f0342005433c81a104e612040988b5f0cf2068424082e904ce040409186ed0de61b9436f8a6b0885099e86d879502ae220a00ac6072ec21ee416082730902005433a826716bf3ecc7e690271c3e3b2480c88cd2b2e228a133c67504e60ba41338157024a1bb437986e50dbe29aa28bc1e10a2d29ae3ca88cd1eea3d9c4518e008f2b445c7208ef90f2a444a133c67505d239648b29187232a436c047815911065c6a00ac60705920344bb087b9058209cc982848108f6345c13380150f2f3f347fe90312032409c70f861382ba053611c83c1001d0056240847b05d2181c35e84bd0d1e344cbf585430b16214400a8a6b0372325200acfd30c2605342258ff91fae405476090250472385c29583c1002a510a0a6c14d138628344fd8b5f1445184e7d28fb1047234ba2c5cfc523163eec7c28e071f963f042c1c1531b01099e133867e888739643cb8c832329099e68b86070592034403680812ec21ee498282c105d21af425e868f1a26180c33097eb05c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cc32d867704920ba413997d703d2055c09286ed0dca096c16480810e0633142098401011602f47a8850d1e9d096e1748157024a1bb4372825b0c0609cc34786072faa14c415186ad0866063cbc6808b0bba14a41ba840b1ec63b7c7b896311ed1102e5af80bd1d32102c750437582ae049437986df00721bf42868cfb00ce0dd46db971b1ec90dd637686e5088621e20f4c25b04e6334c238847508e60ba49c48d7b024a1bb437986e50dbe07a416480810e0633141ba8413080256e478543758e0633142098401011602f46f6971b1e0d07a66bd860305d25f542988d73054615fc35681e884b716c412d972c83d336ac1168e451dfa3494824405d8c0e04c42a7864d0d7a1a3c11d80010ee211d41918471028e11fc239867704920ba41828fd30a860d3c0d082c105925d84bb385dd04e6020403680d103d201741ba8619204240947ca8fd720364054295963086eb0dd47e0836d1f85017636b8157024a1bb4372805d0ada1c74119856f20ce47648e7963123a51c7688a88cd1ee515b637986df0a1a1f3c11992e52232228c754405d82ae049437686f90dca1bcc37e856d0e224dd402e8819259e5a845af8d211db507a61bb8703198a08640f489328daf4e246bd81250dda1b9436b87b312fa15fc38ac0491d9919360da957d0609153e11d860704925d8409880010476181c178865f2a5233c412487b90dc2153c7de900302620004303823b04921ee430cc50d1c323b0c7cb81bf0f29153e30382c10c0e08ec12486bd0cee000432f95290f7233c466986e105e60bc409882e904e6193444697d5095a14c42a78157024a1bb4372856d0c321d1c7b990bb0e3a3a8a30cc50d0e2a1f3c11392208adb055c09286ed0dca00e430c86fd0e2215b440c8b5f1ee51bf6379850d114e3dac2218e9a8c9b181c35e82730476092433b80010cbe54a43dc8cf119a61b84178813105e60b7c170865d05d214a41c4853f059216c4036898b01161bf439e810d0a62151c3268157024a1bb437b86e50f221e7c033882b259e12e424494eb080202f47b982331e3120ae28687cf04664af23e7ce6108863c6a3cfc1570f3e1c4496783c7256d1e7e0ab81250de61e3c286844f0ae625f4860464d99a64e246bd81250de61e3c3cf87b30c9a463a3d9c7b30466395c2218f108f67390c2218efa8f3f15cc135473d8c060a8cb6f86ad308d1bf62d7860304e6334c17486072faa12b4444853109fe153c0ab81250dda1b9430c80670e7a1d1c37e92f719824ba23a3c233045a469239eccfb0a1a1c546c78f788e2b08cc11691a68c33055c09286ed0dca1bcc01c86190e2220645af8f7302063da2388c97d0afe012476f46198e2a143445392152d5a47522a7d38926f235cc6bd857e8477181c098854f035a08ea309c6012f1915fe01c967c8a9f181ca0a80010a9e1a022b2d5b71199153e00081310c0e1af4341854f26160c1c32f952907aa14e46689439111a2fd22a7c0010c0e1af4098854f0aca40847e2900f0a1232da2b2c0010c0e1af43418563000e153c00e87e70ebe092c16480d105822b649829761034204c430982e90dea09cc16b81250dda1b942b2857f15863d6a2b2c2730dae0a0c356861911a2159230cc61906c6142485c89b524351b5e86a8f0b1962415a2a7c0010c0e1af4341824b059203441608ad9260a5d840d081310c26153c37a82730dae1c4430a8ebd0f2a143470c47118d5a31bc388850d1d851c463ca850b1c351b5e75a8f9f1c0e3e140e28d0e8a9f000430386bd0d06092c16480d1058209cc56c93052ec2068409886130a9e1b5c37ac68f304d1b5e17482d7024a1b5c28686f51a6e442237ac1250dda1b9437780390896113c561883313f61b3418d8f428daf3c142218e4c8a9f000430386bd0d06092c16480d1058209cc56c93052ec2068434781310c2660f417482830d5a609c16b81250dda1bcc37286df0a9e143428584451d4e11247bb454f8f66153c225969f2e3234ca309c1b52afa0c1a1cbc3972b6607bc486460999e63ee48a996ed26e62c3a2e2cfb9226a454c1168b0e8aff18248ba43759f8a381c7e08d4d1d690b5e0ac8157029e413208ecd631ab1000630383750cf200041eb846301da0344585813108f62444442895b000e12f42bf81b705ae04722c3cf8b037e3ada2c1c94d1c8d04766b48d67023a5bb43cf457f8c0e0dd433c800107ae2c2c23d800705e235a46b3866086eb181c00083d708c60ba40988007090211ec4888b0b01a203b41ba857f110a256c25e858703421f2c0a385831ae23fca2c1c6070dda1b942c145878ac6181c1eb846301da2c2c21e84b305d2455479d801d21ea1f94363850f1fe6040442487108b072d2c8aa457fa4e2455491a925b1fe64db411c8157007a0f04b3e4375b07a0f5c23180ed01a201fc22c8401161604c423d8911110a256c24082e90d7a19d425e8375036e0b5c7368fe5006e35c453186ed0de61b942248eff0b8a3b4c79c8f291e5e012c2bf4449ab2609cc1aa43758d1e0ba40d08d171a265fac00a81f906ea35c47f88fb91fc63fa44288eb704720f0404a43758dda1bcc37296d906e907e60fc86ad0f9d0dd67698f391e523c5479783c12b8500567358e0b1cf239c463a8e2680030dd433d844906ea19e400a819503561204003813105d23fcc73d8a470202) (ReplayFast.packedGroup 6 0x11cc0958607013e1164200805d000e096c18a867704fe0bdc0548095036e07e411d81c3099a1ab4bbb423b9da6299c3568f2c83f33f9417480391b0e055c37686f30dde1b940fc8413031a08ea0fcc1f91e6a3cbc79c8f21077e084a0fcc0492db239dc7388e671cf208b4b50409585d204c4243801705ee02a40d082f903f207641468d871fda3fa475b8ff11f9e0efc1198094851b1bb437986e51b6a55d479a8ed31e5e3ce478a804b077e102213fc4590262121c00b86010cb6195c0da964901e60f2c63185dd247248fc83c923b0a5258c212dc607000204c40d48487002e11cc32d865f0cae04ac04f8459080210f402e800705d260f43418cd526160c0c2b18c570eca0bdc0d0801d00da02a42b081f90fca1b1c300843d06aa1ae483d8fe709a210643f6850f091e1c8a0d4c09f0352181cbe488850dea1af20d4c607013e343406897c92ca211fc22c840100ba0004003813105d21af434786612a160b8405481a9036e08ec2c1825b1b0e161a12dc6ed0dca3cac22484cc847708ec7f286e90de2361a11dc18f011602ec79541a98c0e027c22c86bd047604c4003800100ba1004b288d0d01a202a4be4847f0d1e1984036843d03420bc40fc81a90d0508ee27d98468353158c00e87df27f21dec9e3837b0352382c7d18eb71aee3e2cac882a10b960ff418883e5302906a61748d870dda1b9437c81a9271e1a6451e8a45295e289a0d4c3890af6262cb94808b01763cd4769876d1e6102a67238fb91dfe412c04695bf26c2452204fc001000e01740fd8001026202a4243801708e211cc32f812b000e0174174809f0cee0c84191814704760c1413f81b7051a104caf7939519c609cc356825b073a3ee40d48d86851b1e042e2828d24ae0a647058fe91fba35dc7f8822d001d0a666c381570de6143479a926b23de39dc1168ba084ff0c140a382e9033e07e413f841326a602bcb7797d5073e099a13fc7810b8a09fc146d2611fd649948f683c702b608b4388427f873a13fc200827f0a1a3fb213fcd870dda14343728f3521de5b44841423b813e0004054812b0262121c2388323028e19dc003805d0f020ba40da81a105f21a4c0ec817524c23fac8d99265078e08cc38841758a1a112c7f690ef18b239da04fc001026202a424380170cbe0174003983d26161a0c18181b503420ffc243865f0d060c0c23882e911ea03ec0ba81f9013e5bec2d6808f051a3f9c6c38db10dda153c22586e508021072054c00700ba000405481fba4da45542869266815301740fd80fb06f6002c23f80010262181c35e868f0cc2542c17082df015206dc11d827f0cee0f543958555185e2b3420181750532154c67142998d5a0dca13fc6831a8a0c8c2ac97d50a6108ee054837b001611fc30386bd0d1e198416f81fb00ba0004003813104760a6413f867707aa0c1cada82470a720dc4ba4859284ff01743038007000211fc0fd80a9047604c40db837b00161af4347866105c2542c07d87810d06351419186e10ab2182425680fb0d1e0dec0058607031e5bbc1c585dd0c2613fc13f839d099a3cca11dc1310d7a1ab4355823b0cee0c1c123853906e908ee098868f0f021a0c370823b0c1106a672384431dfd02a6098800700ba06a41bd800b08fe181c35e868f0cc20bc4174800103f6068434180a905c2052cb87854f0ada453487681bb1e6515b6926850d2291153e67d924a81530f5407d878102ea07e4566809f1fce361c37686f30dca1b7c13f80a90ab2163444640a9895a16b427f808f01521004225841dadb23cca13fd6c304fd06a61bd800b08fe181c35e868f0cc20004178868307aa0b7c170805d03f603ec09886ad03521cac566855502ea0dce476814a8353181c35e86ab0d5a0dec005847f0d1e198400082f10d0606a40d0950b00ba001c1b9828c84770e7411d9260873b1434285926886e7014c16f82e106aa052c430885d13361c92146c6ab0d5a07e41aa829d0b8210dc13fccfb04b749848a6823b8a12498a0fdc37b001611fc30386bd0d1e1984000805d000e1e040da801906420c8c0fd8677033e04c4c13823b0c1107ee02b81fa847707e41bd800b0d1e1984256823b09fe33ec93090ed1e664204920848d073908ee347837b0016180421a888906e633da0fdc55906e207ea00cc0190d0502f67b0917b037e42a202ec23b0492181cc2a823b0492181cbb0823b0c0e633430382c1051a096c05e805d04760924000813105d2181c139841d0a9e121c32d8471002e4f4435a97f509fe0a0c13f856d05f25ef43cb81b68adb04c418281ed03420b2403b806d0589153e23f89350cc1107668d8c7b197e055c64d8a891bad102e5e3902a851b0174000867c84b702f402e823b000204c430386590cba197c1789529036e19f416084cb0c0e092432c865d05c20b7412d82c9035201b4146828f06e2181420e428d8cbe12b414689972e3d0dd61ea888d2449096e3cb818f0a6a00b4aff40bd8476092430387b880bb08ec1248607319a5d8430381310a9e193411d805d05f21af434780010ee211d41918471028e11fc33b80bd04b604c4802850d2005096e66993891c0e3f1475a8fc71f963e147e0808d02aa07a61fd971b001e1b742b794d8817b181c16086070262153c3268cd30476017417c81b70d7a1a3c000877108ea0c8c238814708fe)) (q (ReplayFast.packedGroup 6 0x11ec2408121023a150c7e2915d232644ac8bf82eb0a562cdc5a28b591a062d3200cc7370dca564a008c4c50cf2130c25e86750d1e001c241847b09020474008801900d6089402e80c1003a0164454806304663c5c0a08e5a80c73d1c0a08e82803b018c1188239003a398c78e906b024a05060df8d5680d7038c7e9814100d60ef40a38f8d1c520b5c0074147877a038c0a8800f028d05060718fd30a86001c0ae8141077a003c0a38e031c4a38cc175852b11b215fa0a3c04b12fa1b3c0348e1d1c121d8c3aa852b0ae60e0c3a4854706d60eb470a4141889e05047c98e2d20ca0bac22587d88283038c4be8e1302823eac0d090008033001c347847b090204742418607036a067c0788093003208943b393a92de6079a00cc0f10126038c00c806b077a051c7c6907120720b5c0268c8e828f25f47fa406b9fee4a1c569908c803303c40498fd3003256ec1de815d01c601ac0ba81471f0e323c81a4175809a01247684147a7261bccb868f8e80d70574071804b12fa1b0c37284451d765b447d3401983d256ec0ae80e3200225f400c8edb009215fa008c43d23160044035814722c608cc892406b88a210f48c5826b0b160b5c667897d02e900460da80f10022024c7de82d700d507e60e081bf1bea1ab46fe41e9878a4aaa0f3c0890cc25dd401282e682eb003c8294147846208e4898411dab12090c0f38200812b012c38a409380aa08f4044406b80d6455c175912680d700e409286ef08a225f413582132091017602e8ffb04663f4202ec23104723f6202cd0930466418200ec23104720c6483581f91e3900661759062802308942d4811c800f181c09880070002017402c80110032096c2ba81fa8033004402c86070aea1af4347801100b200043038695003211640768b8b18ae107c392975f0d05006602e8001000e0064930914d0a1201aa00cc01100b20174000800702620ba430380190dc2024c00e823b1fd9024e0d08174803b00740ad81250de61b7c0f4850d043a391a00ed14f21de34a473b401980020044347869500b20144073809300320c8c1908089028e11c404a4019800206d400c401185d2001c02e80010c0e04c402c801104b600740ca81ab1fe6499c73d90f51b0e037c37986df04cd096e22c80ed1a1a107c6b08486803b004402e8001000e07ea008c059000204c430386bd002203b468684870cbe00740d688212615007600081310c0e016435e801101da3434243805108b2107cb618da7059e196c62b8417110a1a3c34195bb036e1f042a185dd1b65004600e8059104200040d68010803b1a3c02c805100ba0004003813105d256ec676801d04b6068404c8175064219dc1cb818f120a30ecbeb86ad2bde171413f8f8b03823fba13fcd870dda1be41ce92612102498c2468cca84b733b413f828d1b0e1bcc36f825a851b3ee47d181b91f1509fe8a690ed0372420212dc1e904ce391c0dc8e2683d343bc28690ca803b0174003800100b21a3cadd8ced026200740d08175064219dc1cb80510132249409882e904b6361c37980390d1e063c48282dd18765f5ca8586ad29c65344af78473010217143818157073a30b4930908124ba019c6604175813260f43e5818e803b0ba4003805d000204c402c95bb19da096c6c386f30dbe06dc00e867705f236d40f4817504cf112cb8c41e9a4c2420493291b302b6012c1e38408803b33b412d8d870de61b7c37687010d06158c0ba81e902025a2c0479719030a09542259081003a35543ef874b2745096e7f68feb047714347dc41e9a1de432c28690ec82eb391c0ba8e74812b04c43b88387131501660988607012a07a40b280592c66244202cc059012a06ac02e8001000e04c4174823b24da499c7f98f3b1cf6056c092844304e6525211dc1e900b202540d5805d0002001c09882e90d1e49b49338ff31ace3cec73d815b024a110c1399253099660f41aa41a9835243aa0f4c0950c0e027c02c8095032a017400381e91e7643d40e2908883d3016404a81ab00ba0004003813105d2499c7f98f3b1cf6355c6c34059812a06b430386bd00b2059438d847c8353071483d4059812a181c02c809f910a579202cc095032a01740038131013e145c003805d012a06ac0ca809f03d204c400081ad002219dc09582e91b0e1bcc36f81a900b23ccc775821d8896320a02cc6df0d1e06540d581ad022e016423f823b038a087435690ea847741f41fd9080843b072c0e290f080b319dcab2877105e636d40e481c520f6016474541e99be2389c0e28e3a83535a2c053808d1dd5027e3478095035606b402e8001000e04c400886770256027c6528fed1fd6382c75b8f8b1fe20f0c01b808d009205540f48fe908fe5bb47e782331af9027e098800700ba02540d58607000206b40ca80110cee04ac19082e91b0e1bb437986e50dbe027c200821d03de0bcc486829103525b64aba8e3a843b36d4aba8f2a83533ccc6f88eeb0d6e3cba095c05f1b3634f204fc095035a01740038266802304c40088682812b04ac04a8607013e221402e80071ad2359cc13412b812a181c04f845908020174000800702620ba40d4812a83f306fc6aa41a9812a181c04f944b2c9104ae8aa8ff31e76422473d821d037e1bb4054c6e52db10256303809f110a000409881a9090e04ac2388147000204c40d48487002e) (q (ReplayFast.packedGroup 6 0x3c0b8868f000e19d40ee942b00fe034407b80e901de018cbcd96d5090611ec24081950f0e150c16581eb017e02d4801812b04fe047400c8a3f255205641a68a7306fa1c4205ad79b2daa079c05a82f6817f5dd410d4063801e05c40ee80ef01d203dc036807f2856130c33a82a90542074c3478007090611ec2408195023253cc2a1821d00c613443568147025609fc51f80bf30be0d320a3d4f3043a180416581472eea4ebc6b2923704f20b9a0a3d4bd0d1e0884534814705ae0a6417b421d875e13fc10e82ce86e7180c14e426b925610d210ec21d04d60c668d7922705d63f9217bc44b164e2cec59a8c8d13d50a662258b6705322ba2173c2b3055a296a16bcd65283e3ffc15b860b12fa427213cc2b70c16113c13c412b8256155a167d003255e4adc84c92b51e9e3a241dd889e855306b4007427984f23f644be906a816b02d4135c60b04d50a8600784bd2a750a6615687f2852300d41628378851b5f4c308400f897a530c0074281a2ea492c1af927c84ff49d480182eb238909ae13c91c884cf17242e6961084b71724b0c95c8849f055c647414180560502109c2432ec60b020fdc21303f508ee0df8f5a843b1114598421586f6002cb7394f08427038467641fb99da039406e8e5083f300b4bc741e9867e19820f3d79b29624d720bad657318a0d320a3c3b70d3d0506017818e81830eac292873e817f0acc53e4095855a5712031c60100bb10dc02cc43307e20eb200ed037037a421200ac1b90382442a008c68f06661982007c0070cea19e40088481002a0064303801d00b2003c02e4019846e08bc11a80c1237d003e33c86750c0e003c03183bd07820254b6280ed06be3a0c84980191e8d02561af929080c7018c1af908c80c7181c04a96c501da0d7c73f8f3f003306fc15982ad0981003e3038063001e02fcb62845901da10040a0835f1daa012400c8157090621420a0c35f1c5102fe1af90930c16423a007c03d0c0e012c0a8897d001e5b1422c80ed080202fc00c835f09063ae205fc15100961b4437481f906be0ab405f8df2801f25f40a88141001e0d7c2418ff882830d7c740860b1d05018e303806302824234857815d0c1642acb62845901da100476d804900310506303804b02a20254b62845901da100400c835f1e7d02561af92850c164a1a031c35f1cfd0176303801d0902005402c80110cf219d49c5805d00c6462c8be83c108b22e2c20c905d1cae3c44200919b011a56fc2418fca80c719d433c801d09020054303805900224e2c02e80630282413482e860b20ae5b1422c80ed0802025476680190906304a0a0d38b12fa05040a984831f7505064be804b0c0e003c0a096c508b203b4200801909063ad20a0c4831f89018e02e803d0c0e392472b8e230c16333c02581531ca2381c36896c508b21ba407684011bda5b4471b81991c9501763038e4f20a646148ad804b02a6182c8bf96c508b203b42008f07011a00648be841923065e0405d8b0d0dcd006604680370da2006436e82a9014d016606880e101ca0374b628e50802b120c240801d002219e42618675000e181c0a380151fc648ac83b923305ae22a41e0804b0de625f420480c12359005630384c3002200740a384810cf219d40038059002a06847f2907912fa01741e09238802b19d433c80590986051c34781b700c6050400a847b0aae5b1403680ed023205d40d7c33306a105d6928907b248e24fc7f3414781a2118c676414185023ee48a590cb2096454cb6282d70202012c1e095e880c710f40318ced05020054127815d028101660608058828325f4007907c803b06c400e40c1844a537c6b24063877a0f1492c4059846208e48da401d802219e426186750c0e120400e805900c60304b248ff88183181c1af96491fd5018e303806301820384b24811da50a423c94883c1046e25f2060d649245d018e30381b52c92018a02cc01d0022130c33a868f000e181c23d96492d2e0304330401d8902004433c8675000e007408e814101c60b5c02c860b21264a1c02580ff077a1b4c112822f1aca537c8df405981c61a3c83b922b028e353c02580ff077a11ec3698661044a53ca00ec01d00b20d7c0da8fe480b306d402c401d887a4e2c8c581af02ea039400e41af9f72182c7e54175887a09ac3058b0e828f41dc8d69233009621620a0cfe30c163fea08ed1450c16458a060d16906a20ccc8ba405980ba038c30583c504720162031c35f24790176bcf924280b325f483c401d88a22c3a008c0070c0e004400e805d00b2120c031867500ba19e42408121211e3fe49489285237a252474040638cea130c262805d0cf2120403181af024249d2031c0f1012659248478ff925224a143a383c103b625f202ec68f08f6047202cc01d0022131426184bd0cea1a3c0038607090611ec24081210a863f4c060805900ba08f4b328661028207ac02a835105ca018a02ec0070c0e01740a0d2b70462400c84c8e89127e4aa202ec1a100b901660ae8058818306d40cf80f10126471480190992406440417581b9136901ae567818e80c70b041a885dd27e65f7c49584fe80bb0b041a885dd27e6545c1a9865d2fbe4df485192d102ba483474892c90612078406d821480b3419c7eb8e5f239e476c02580ff01b60f0411c86d2803b004433c84bd0cea1a3c25980070906) (ReplayFast.packedGroup 6 0x11c4b5384bd302521e612e943690ef44b492948618b625242250c5f72e4218e2060c4a1018110762aa98c084eb480491b82751e950ae620e82b890a3448489a822722451d56283914e85730ae43aa81551f0920ce428883325ee0f0496e485990b2463c1df917e90b30f0c1de918090a30f0c1de83c525c920ce1df83c725bd0f3e336945d27b903061e780c085cf0b9c53d4831ad4e4e44392482b96a2134c5a3481980fe25423f9c2ad06cd1f96269844b10611f6615985cd051b0a3428a47d5887e55023e7c46709a623023e5c3b70f191f1e2ed8bd08f83007c61c47b996122aaa3d9c2a715791eb6b1f867c8f3f147c2f58be28f2f19cc4c747958bd654ba3c0c2a704a609b23bdc07b0d011dce3a7872c8c1b1eb4306448da57e427c24692c28c4b172c312430d85aa51ac18647718a360cd42eb834c8edb097415f47658eca45b20f6c26105c607b2319c5af0b6e18ca3b4d87d30391d9e86781c7209d1c7638e91768ecb49dc1af92408ec71cf48684755883a0ae47e340a384c6028a39bc505110a34742314245848a0802381c08500fa1182314c73722e9155e67d85568b132f8486d40cb8b12032a21bd4090c52187caf5405980b21c0cb9140598bee10dcb91857d00b11d2602780491ed91d1e7ae910b038a42923a1d87722151c7638e8015802a40f239fc0f90c5e315a39ec1c720a11cde88381b921451c8e31886bc8e3b06e4852471b837606e476b471587565894b6847119eba42940df91768e070f3c219452ba5c64bfc29591de8dfb1dbcc0c46f5971e4cca2b0c5d70ac11baeaff96550c6d1b9e2338c768dc3107c678829c8daf17242f095088da3179c35bc5d72a111ad63a593f91a0901ee191807a8d5f269433e469f8c3a1a7a355c23727251a7e31380f381e6318a34ad3c90ca51a4e48a94ae8caf2f2c21f8bc08c9b16bc2db86388c930bac1348a728c8f4bc498185492445186600583c1076a3712309c00b18e6344465a8ce51b9a0fec62c460b978a22bc5c246099abe0d7c6bc455989ca15622e7c05100ae10ca2e2c1d722ed16b649584368b53075c2b742bb85760af404445938e6212fa2c6d1ff124d162e2c584d909c6305a2c5ca4309aa28ca2c3c5d5087e1efa2c1c69911fe1a5a263c5f72f1610c203ac64909ae12fcc38880b098e4fe403a4573a7921a5c3fc93f1261e13b22b7c317190115b640584be8ac3173c1a6455989ae290a2abca25087e28ca2a9cc29054502fe301825d017e0a8a2a7c5c92b82246a2a2d4730d31150e2f085df14a514e60e48f04835306a4796439986da0ed41cc45318dca02e228bc5171e1241540e290d28a2f133477981bf207d13360dd81b91db911263f886eb0dfd0b5e083844885430a8416b984e875f107c1d7447d8faa281c51b4451ae825dfa1cfc2a5073d001606d800487df17e41f7444f8b96191a224c1510ed1110e2e4982c827f053c09f441d82ae35da02dc24500b500fe1eb803e8827036c3b944098cca5562203c69112f1100e8a19075037e3c9a1ffca0718350f56927979322910ebe0769896875b1a44aa243ab812231fa032c0df00c90e7e2db85c1269e32e205ac0b524fd0e5e29285230b7616cc5f64387870e038c0709262870f4544072919086fb0ab41598a6484130cfc1ac41598486056410443759c6e388c0e38e54823b047486d905f038e4672183c0ed29a1047608e81b9037a431a17bd5bb12ce02c216bc1c303823b92167c40731063dfa154c3bb192d0a8682f919d03963c4a14cc9cb190909fe43b90b08003000400780aa849715145339779210907e60ab815d1ff9047682281c12239007600e9786814361ac8b8404193160c1200cc88d2dce10d2000c0010c0e003c02080a1023a5fd4357868f0032315c2ee98ad2f190066303800f00820474bfa868f04950006050811d0082003cbfa86070b1a5d9c347867b098a0f5c0fc8019000203dc1a8941283f3181c125411d801e028430396c500fe000442040a18c0e1a3c02080a104fe07e4125867b001e047400998512c8256ca08ec68f0082028413f8607049611ec27f8001023a56cc035866084970cfc23d86612c9e26a20fcc19500810286050819f008107ae4dc91948143003c13f824b008213fc23d80a1023a004c3a140a18d1e56cc330833f098a1f1c35784ff30a202840fc818f086a00ac3818beb021a07ac680427f801e5fd213cc33b05e20d42125c00f000250c403f8840847f211410788268233197432d8118847b0c2494140f19e2243640e2905c8083130c303848301e208f40db9649098a003c02092b9248a182c5f8867b258908f624181ab098a03c400794312e2a50ac06894c3194249120d7c287273d03c60d981ae808303c44458040843b326410e8ef9037e41120d7c00f0c0e00040d782c127a20d4210ec1bb03723b920d7c001001e13fcbfa84c30d1e181c0d7841f2e2a11ec1a883330cc259743a141af8002003c27f97f509861a3c303821d08f606bc330421d8cba196c08e84632c922324036867f2c3604620f5c0fb03d6248433f41eb959a0a4c07d41e7a482451c0e0907882b30c0411f8306828f112c593401d803a07040dc90f0825745f467a8d27193d0476b2c8cee817f08f461440b5a49e0d7c8bb406384965d82007c679097a003a00cd6f32dde063a007c2a90542)))) (q (q (ReplayFast.packedGroup 6 0x1c7c15987e111720d8c308836704620f140ae841283ef19b433282cd062e1ee43de95030a360cd42ca93b3079e203440981370e6a516c3af958305de259499a822f03c207dcacc97448f7b19b43ff87f9100a516c987875f2aa61edc0e093348f730c5c332943d06c61654b0987588ed31ef43b48bff17f2300451084e500ea12fc3d19859176d1da65ff87b9176e2a943b48b768f731ef4beb87b88f7b2ffc3de8c010f9a28823dcc7b916091f36599893903ae2ddc18b97cd2b961d645fe93f90a3626845fd47bd97fe2ccc5528a210bae1994272953f16ed1ee65ff87b91442075c49c89a117f6198cc318aa48f732ffc3de87b916651ef65fe82ad2b9220143af8be914411ee60038bfc8ed3514c3b3d427100a1f423b1c1d72f311d86402875f10021a6c13688c506c51d0ea8182b327d11cf640687b6853b218414e463387b618ccbe8471da5aa45ec0e090a88e3308cc8e5405d8bee017208ac51d0cce0452383c5d70baa2a9a37ac34f0e0d183e265868083bf077c58a45a79612183c3dc451f8a3e17ac2d34297a93e0a5c32a443982fe4d32005c00b08711a8600595da886f002c21b469f80165fe2079c00b01e51986005869e875b002c1d6429980160a62008c00b0021197600595d28cb7002c42e46558016272a265c00b099510be005842e8c93002c46e461980164d6a309c00b304d1826005978c8b8b002c3e645c380164fd22dec00b2dfd16ee00597de852b002c14a45b38016542a04bc00b012d16b600596c68b57002cad9428b80160a2a2b3c00b2dd9129600584a48a73002ca7145278016573a292c00b2c11148e0058c848a43002c40345198016170a277c00b0cc112c655597471501124e00586912252132cc23446d8bae1754557444182f229521f6c3e10ec211043bc8783081d0ebe30085ac872f052c0a4802900fa03221a0c389040507a6005868f03d10c7e1e387bc860322bcc2642fb8bb618da123c5e130ae246a021c04307d904ae3b381bd038240ea00ac71d025600543b14207840e091c29c90d0848f06f40e18ef0840f1d0c8bb41758ed210ca0a9c4e50b8904ae0de873c820b054c0824127a76e285ca004121806e26c208ac6730fd501ae08a806a8233139c249410584560c7a024c3b9198100fe38c837e807b03e41eb8980801700f400595e70091002e01f803d009205c4a15803d034e06ac08c85270a42197418082070cba0c04005837b1aa632a46918c671b1219246b54049807a002c1bd865b177900fe0d6803d807a04140938567007e19d4024848300aa014c32e852131460c0c35088cb11b629bc6c940498ace120c2b3803f020a04842b3803f0cea002c1bd9681024e041401e96a709861314291852517d60124c5186a10cba0c0c290812b057633e46548c210682091c2bf412b8d7a00045a88b6116ae2d1c41587e31671049e2b3803d023319e46ca41058ace00fc01e8679314900fe6ca803d8366159c01e803f02320414090867e8233148c2928567007e12f45f583d70b6616ec0958119024e1aecaef41278232148c2928567097a2fac09586750a42149c093820705d228e46f08d111abe37042778cb4824f04ac2b38119036a19d425e803d00160dec29081751472182208cc1b5034204ac2b3803f097a195409386bb075e131449081490231049e21e84b3024e1344291933b0de904ae01e9640807f00f42b3803f0cfe12f417d80010d7606840da846d007e00f433f812b3146197418182fb0d7606842de42fb8ace12f40d081b50a020e5c53c86128257148c2928567007a00fc33f84bd17d6002c1bd96810b6614842d58637126a06840da82fb000212c49c08d4b188e14641cb8ca30c2604ac6708cd919be307c674412b80160dec080824f025514663568d6e896300f401f867f05f6159c25e80010b5606d40d085b30c6e197418185bd08db0e5c2c5861285f716ac2d9803f0c6e00f435e867e848f055c0ae8ca6807f159c33a8247034200fa123c5b30a4216ac29198a3048e18e4c4d403f807a159c33a803f0a46149425e8beb0092002c68c8dd51a6232f46758d7f046225acb5b403f807a159c33a9640807b06842b3867b05f605cc33c85230a4a00f4c5984bd290e2fac6558619036a146401f8053096211b468c4519a90e002c1bd8521127e05d4236ccbd049e33aa01ec5670cf60bec33c85230a4a12f45f58cab036a62cca43800b007a34646ea8cbd19d631e40ab846c8093012428c8c468acf252449986830ace1a024a4c94d126662922dec5bd0cba0d44bec86bc926729240cd8a4912a206cc0d89675126619dc4a44933949225440d89675036619f408298b3126525265b189489267002c01e8d8d19b624cc6338d231aa634e41df8269009a26c24a8ca4903665a1a4a6c1b3149125266a9800b0a42319c6918d0b1b2524fe1a08cf301ba316a49ac3411a120394679493399f2057c6c64049809e012464849258c0a2c42490c07300da118a3e5c4050f95025604a8ae0922b107c22c4911847208ac11891a8921b107ca4f490581ee4daa47ac8f522b116262c4911a91eb0c2489c48ed8796591a11ed211047a42a246ccf5f19ce45e2468d03b037e3bba464cf4b212e071487f48c1897a0002454c5f50bee140a451c9e3149e54dc50c489fad4e0a3c392488b845a040a441d88b0afa) (q (ReplayFast.packedGroup 6 0x14c4dd84fb285625fc42a88c503ae139c43494ce82f3012402b805500a2317c1938433059e05e44b0880b0c8e4fe42c2895f0a3625a2193c05718be0124037806d00a201c4039839f02ea1614448847d09fa202c9e393f9064e4edc3b9c51b130913f6a0793330cd625d223ec953128624044a0439f8d3a0e7a18cc891063105e6a0793ed12c101260248179112d0e7e44884fc863320f44c1417980921aa4356847d00de01b435d81dd02f201bc03681dd00ae01440298891000e13fc21a85c108ba22c41cf8319126d0e7e4118835103e199422588f0863301bc012805100a601c40cd81a1073e080419297e90632208a0bcc02300420144029884d126e05e40c744f3ab92199416687ce89cf008c010818e88fb11f402489b30d7a1ab4273885500de01b4028805303ba08ea273c44b12a511f602484d100ae1aec62f89bb1356503c40593c7064f22444bf8953295e2642024c4e730fe014402b843300aa014c0248961106e218c193891712ba136447b93f3115a083c79287eb20e50c9e029805100ae10cc41b8d2b00460084193818e8093139c02b8053009211f426d84f3095e25c2279d691001e263223ec4e7009213cc4c684451182015c973805100a611f425792ed091e25c2279c6bb09cd012626a84e700ae0144279804925da003cb48805700a65b2c4bd404989ce13cc02b8053096612bc02486bb12f5012602b805100a611f422292e700921f5c0d992b489e7014402b805308fa12242798445000221bc97344f3b0fe1aec4d387f71295139e46684f312661dcc34a805100ae014c273847d08ce21243d387a90efe200c28d89570baa10fcae898812c624b9a3b9c4f31266233449c89830ee612ccc408956927313cc49988cd11224f2c3b44933919a24cc448897e926750a44dd491398be26aa279c891119a014402b843300a6265453c8971127611f4279843f10224b9c363848f263923360288057086625a44b6895d119a22444ac48cd8cd6137423394fd0ff21f4443a48cb8a064f54280451780ae01440298516918b014402986bb043902ee303806d00e209cc15680ba8d6f17b435b48bd8bc6606a424c4d52869201e33889128fb352bc34583e504a64e9a3d9c7b31625113e998844e8eab142c3aa47ad88de60ca3d1d82f0d2d1e461d38724862717ac189474591820e72396c98b09dd1c3e1d3855e8c1b19cc3e743138ce2083c189454b8c1a152a37bc4e526591bc60b783248c6b120c09687ad0d01168622285e30fb115462d09620893705dc3d1441382fe13649a493450f52551a11dd1750476428a1edc17f2a8650bc55d43b58e9657c204bd1750d5a465203bc09700ed0bae07781dc8467452479681bb21d5061684d81b922d905ce2939512827f178420993c2812301c40488f491eae05cc0c28f1303ae061478981db027d06160d68f5682e718d4764413f80a63b940a8803901223d2402b8f6f00aa3c9c0298ee500de01c419282e911a61fb4379848f11163dec33d8f80820b29b400140e78a521c3c08f409180aa014c772880701ce041409f80911d9104fe098810500aa014c40388ca820b009403882e9020a0bac76481b31ead039e0298ee500ae3dbc2478f7b01ce120c76440e781ce0ba4012807105d604161008f1e81cf0154029880711963b9479381050e8a1bbc46981311d9102ee16380028123558409f4003abaa491400181a121e9000e499855124da120c2a8926d117a075c7f9803902025b6c37686f30e02000c93788490a163cec933805101da0f5cb5e841b24be56ec73d808f030e134c1da835b011205a4844400383a63fcc08096db0dda1b9437c87010de600e42a8926d030a499c37880bb0006023c0488e7b1e76039c028849b036a093c9539413044a05cc119808907b649c205dc55124da22f40eb80bb1e7613fc215925f114e1bdc49c882521111bde18d923524a608cc33d92708de3154493681d70912127437840bb8aa249b40eb81890176497c20096e4830b13442a8926d03ae10f41eb850f2d9a1ec479d93c70e96024405d88cd030a061ca1a86510e591bc61ad90888aa349140da8e7b01b6068487a86f103ae06cc7f981010a1a499cb6d86ed0dee1b9437c87910aa2122427f8401083e55d479d45518de222f40eb84b9027a231484444298aa210a445546f18a1249ba089c11309dd059e0b397088dd31ba437896da927f05b45a0493982a255e21dac04f044a4e4c1dc83b524da120492d493582be6042081c239020524ce06d80d51cf656ec79d48dd883253aa119c233045a46dc64e91f489370f0c1db83bd24da497c92d842b093653aa46dc3d12d7923161df83b924b6497c1b895a0917b05440ab9089299a3fca45cc0ff2b860bacb3b424d849a247a434c47b03d111f64348ee087ff0ffc23e485d8a1a4a52415c50b0a124a32181d86f06051cae395962f0d0517fe30285ff2721201e79383091dc91fae0df81cb227d1f3629394628f7b106462747b99d8a19723b9c05323f11c7ea6486828c8311c430c444f887632ec2184413889e104a0ffc1ff003d0cae99e817f06562dfa12bc2572f86190432288bd0ee518462bd855f093619f2258c2b3154e12c455789c315020ab45308aad04ce075c02195cb15265f5c53944b18566181c556800714e657243fc930f0961104e2f085cd04aa) (ReplayFast.packedGroup 6 0xa012c0210156009c34e805500a200941ac82a2804b02ac0138025126223cc45293df101626744364025804a19b416a958d118601d44594025921601d447e40218156009c010802504ca02c44988893121658342f380a4816302ac01380b1029a23cc43286d11205053612880ab004e0c04405874b133a4e8c43640b1804200940558bad04c902ae01f94c704ba01c4036876d004e1a74011805700a202acb8884d10162224c46182a71752000c407890b0d7a011c3978795135502c601f94c704ba009c058885f1166175c2c986988163015c01f94c700a25c44268840100e201b43b6834f004e014c2f78ba9101e1cbc0588881054e501ca11907921d2076c38a40b1804e015c01f94c700a25c442688ba910164edc9fc87d110e502ae036802300e6116a048ccb9111e0a9c45f4049a78e58a201fc03f0092009c34e802300aa232c268843d0dee075c2f385151312239c4a1404982ee00fc43181a100a6009c011843d00ae024425780490cd613dc999965b1021024601384e500a601441508023004e1a7439186790ec901260138023087a25c427893c10f5e4fba01fc83f02ee009c37388911075009e013803e808f015c02a862b0ab9009e013802300da01cc35d8462804f008c0368073007e116c023802700460144b5f868f012210f4036807327565c04268937f009212cc33e85630c5e002c0018251015625fc41d897312e21da4a4b8ad50f625212055c0510122035cb5f8049096e02ac058885512a602ee36594ae81631a2cc3f847d016226644a094af07ca1754a5187ab0f52147c322942706620532058c05700a2014c331851b30721ca4a5187f9100608bc9f886c7116a597c2668514815701bc036807100e620fc4c8898512761b142e8404980de01b403880730092143c3d893c727f202aca578773132102ae4a9851b128101264bf897130621da2023c027008e1204a3e4047a65e009a01fc95713760c644ca40279242008e024803f008e008c05d8051012201b402b8055004201c416480b1000632e4159892510ea009c4318175098102965d689aa804f015c028890f1d49008e4d989b7004600840128027014a258c2b9898c814b26dc037806d00aa014402985cf09a202949ea89a7109a07744c6940f09360872052c5cf09a226dc4bd866b131a119ca7e87f90fa2223a023c03f0092011c052884d015605e427d883682f361fc02b805500a220dc422883b0c0210d42ef80bb107e0f7c40f88350fb624943d382a50df90296037806d03ba0294011802100a2014c0c7821c808f01242738049007e0294426805100ae218c8c6823f064e61fc0238023004211149758815108a20bc1c98391031e20fc88b88270306060410682d6814b06940bc81eb014a065c9de88ac814b07ac0d2987f00a20294422819712c202dc2228f5a814b069405280552a3507ae0d28179014a61fc02a89a72a3622fa0d2c0a530fe0d4c0d289a7117e083c426806f00da0154028805303d50696036807106a60b1c0d240a5920e02941a980bb114102964838179014a069665c8002832f1804359417988ba06942dd40a580da01c415f403f814a5c041678179009200fc4b6899512ae173c26885f70f8e0e7a01fc0a5009200fc0cb81312025065e01f82e9014a01249698057259a0edc028809101b20154908805321520b3c0bc860700de01b4023807100e600e40a788d30de61dd4445939308a64b5c114822711c6000cc1c861b0f8e261201fc0a500924b4c02b92cd00a2024406c80552422014c85482cf02f2181c023802500e200fcb018197202600e40a784030f96089c10091cc8807238c4c48cfd11a9065e052804925a6015c96683b700a2024402990a902f2181c0cb8405090a4b1a0cbc0d908a61e243c586e50db65b4408b910f032e3a5201fc02700e61fec8e6803f071a4b1a01fc0552422089c02b92cd076e014404880d900a642a41b684032026101401f8452880b0fec0d88e9488070edc06c897c859f05e4052804912d2014402b981d08ba230c48580552422015c1078912847f0144048805700a608fa0bcc0a5009205e211fd6f9216d05e6028809100ae4b4c20292cc829b22dc1a98922825f094c3cf40a58092029402b805109a20b3c21993fd12da135c4ae40a5825e02944b4804902f202944dd85f50f8e254c037806d00e601c40a6802504060124052843f112601bcc47942b02ea2152052c12f02f20124037806d00e201cc052896d0806215a052c12f009217d43e380a5047e139c4218663104e5ed440e44e780de01b4201423f8bea1f1c02a8051047e0d4c14e882f124621b415281750cc6540c0e993e8847f0c9c02b8c5f00a20244037806d047e207c201c1dd02e908fe05b823e814b20dc02b8c5f12c20124037806d00aa014402980a5122e4f4445688f7041e07ae0ee8402814b20dc02485f50f8e257c028809100de01b402981dd043a07ac05081d702ee03640cc819d30ca0292193c0510122015c02a9219080a48720bac05100ae4634048805303d606fc20290b6825f01240bc832700a2015c0ba8585025e255c4ca839f9346224433194a3130504be0288057009205d42c28179064e17dc09785cf09f60e7c23ec835107620fc3f18842873f01bca15804900da01c446284e727a20afa193c05100ae17dc09785cf00de))) (q (ReplayFast.packedGroup 6 0x1d8a12dc47505ca13ba09ad2370d5a4902078c33d01e1030606080551781030612d8bef06aa520a05dc58505f5015634780c1026a2dcc13f805517aa02ec5f7844b0d3e286c09c81d720b6027c85c40bb8d7602ea02ac0bb0d76030402a8bcb0cae286c13f860317de0a349f783b5124d01560608a1b026a180c35c827f01760ad402a8927051b177c22585cb03ae0a341598a9e856b030412d80ba84ff030450d84d917bd04d605d80c1026a096e35d8bee826b13440608bdf026a2f5427d8a1b1796075c2d08a9e826b03043f281d71435030605d86bb026a175434380bb0c0609fc26886b906e603045088a19105a00fc02a844b124e177c509800713d20c442a786652b960c5c166825b0ffe0adc15a84092a5a15ac3d640c183ae04d40608bd316d6572c0038b28818309fc26c80bb09a2180c35c83730baa015449382d3066a199406042d389b2134434788010ede2f7416998470ac6132c29387f486e70dcc26c84e317890dce50784d5142509fe13f8a9906e62f241db8a1886e710fc1db93ef06e62f1221fca0f1426178ca4b87df2762270213fc13504fe13ec5e98a11179a10ce22593ef06e7525c3d8427f817604d430186b904fe284450c8055124e177c2258829105a175418887bf0a8a153c40081d903b60ad43b782d3078e504213fc1350baa075c13f83110f7e200c402844d088e112c363875f125a24a42898365063a0c6ca08427f8baa2dc422587be826b02ec35d85d5107a2f74509844b03ae137c3df40c197ba001c59540bb81825afc21980bb1422284c50a94af0f52200c28d8a1a817710cc30186b101825afc26880bb16d62f3c0eb827f026a2f545e681d7123a246428d949730be20043ac87b1089a111ca3a8513282231c4be640bb8866030405d8b6d0272075c13fd6bf0c061a3c34f905f118e03bc04080c301ee006413f40bb81760304b5f86030d62134422e843f08c213142618291053a18ec33f9895083e5c241b944618d1e1a7c4b7867d0d02163cb1f8a6902de534a21fc0c12d7e180c230867d0d02163c191843e88c30304b5f8603098a130c21fc291053a18ec33f83ef88ae01ea14ec20d08ae030c1f7938505390a8e1628085054510ce30186b101825afc26881eb087e249c219856308c228445098581143111862198563087e249c347869f03d611845e981d7089632bc169446183d611845b68bdd0272075c225905f013e42f2230c1eb0b0211765b894af02721e9424a94a317dd10ce0f58432887f07ac2bd84338cfa000450c8bd317de15445ee40c18182249c30186b10d1e13fc3088471225212f4265840b895a2234b538405826218d2060c6030d621a3c2a384ff08e244a4c4584bd0a72132c25680c127220bd4b5343b783ae161a1b4cafb080a2be42058afd15fe0edc3fc930f27e20da458084d709da503c2c68af688172bec0038adf15fe0da458084d70cca23ec3368ae6880b297c57f83691602137433590470fa216743fc93f10fb62bea1dbc7d114bd0da62028af706d20d54b87436995f62be41b483b715f902ee269844b017510161b48afb15fa276457f8a9b000e2b7a201c5630a950ede4ec81d70fca2bd21dac6250f690ebe22584d927de1e84aa1439f8a02140c253981c80db01b48af915d0a0e45821cec1d70ec61d0c3ac864507690a6607682988727075c1b2889d0eb10e4643082bf31290d5e322863f2bf90cc62dc85b101da148a193c1690cb90c661568002859f057ca08402180421cb2163c021075d00f6010803c858b00843bd42bf80421f4a135c02104d5032e01080ca85770084bfd42a380421aba03dc02100f50a4601082ba80830084020426580420a4211fc0210a79089e0108c688037008400d42198042226a106c021134907ae01089a0834b00842e241978042193a0c1c021132d0606010898a82f300844a741758042251a0a6c021127903c601084768163008449740ab80421fa2052c0211255024601082c4806b008401a408980420222039c39d24c101c647a905080df0e74931406d90562174947405380a6430a02bc40b1f91014e82f850d2179014601086652946119c34386970ffe014451289a114461e5c4fd40518cca1a5c3fc93f13076287c023867309e5011e504803f8c02014c35c86b100a200fc02a804713fd015601093d529520e9c14982190cea12a423c8cdc808f1724300805300a21ae41a989f90d321fe49f880470b4a1f6c50040478b9260040234053941213ec4ff8a01107a27ea028c9d713f6112c4788665008f001c4f3403f937e0acc50285df0a9e112c4fd4027a2a21d548a6402583823c12011c5f50a3100860118025007e009c485802111d226ac9eb88130ebe0c5cbe68854804b01b402b807318be0094bd7403f80de008caf2802700ae01c4332803f104e19b4b9e884d18be21142f397e3103900fe013803f0d3a008c028805303ee087402a86bd008e240a038c06f004657940108027007e1a7402880531046087402a86bd008e237a02ac027007e1a74011805500a2014c10e851703ae1af431580f10a92412477e81c5219100962fe846080430084055802300da01c401280910c3e0b22048c5b70b6a009c34e802300ae01540288091001617cc2fc861d06ae4b3490892d710ee152445d4091804e1a74011806d00e6118435e86050122) (q (ReplayFast.packedGroup 6 0x2ae073909f01b6402c07f814f009607147ab968f27d650ac4108e8f0856000c93d80df256208d4c5f408f81ce427c06d900b01fe053c08f86ed0e020d6c0e981ab0a263a3c3d88065011e4f1c1fb87db030d019e13980db2016039c84f80b100ce03548b880ef015644140dc8d55063649ec33d92c5089a08b45549244815702c406a80ab04e602c4077809901b6402c073909f1b320d6c244850127a216ac0c740ef81aa45c4073909f01b6402c07f814f1eae02840779105023e067c37685311d1d03be2b296da81ab0354b8a8f5701b6402c073909f195a50c400180ef055e36b474740d580264ae40718c2b22e102c600992b901ce427c06d900b01fe053c02580d5185602c436940d580264ae48b880e301ce427c06d900b01fe012cc1980b1877a03f2055c1d722e100260d580088153039c84f80db2016053c01c804b015619ec00192c501ca0f14355409385d2039c84f80db2016053c01c804b24f61d4c058800301ca08d49c9848b078a4ab456892c48027036c80583d70026441404980a903a606dcb2384012b763d5c06a86e92ae902a61eb8013220a024c8b880e7213e036c80580ff029e0f5c009811f0dda1b940d58e8f220a5bac20081030709024e073909f038e071412492c28027579c009403d9b324bd4b1684210caa4a9a009c0130912036c80580e7213e0d6c8b880e7213e02840e097252585004e05495e701ce427c06d900b22e2004c01e80030cf64b1422683c102b9004e06d900b2e4a039c050909f1aaa0f5c93d941302f20c2407c92c52412004c04941798e7e504a009d27b22e204ec06d900b01ce427c0258239044e004c0aed2ad077605e2054c19f1d1e4b0c073909f01b6402c07f814f032a45c40e0815d2562068c08f8b8b0dda136c0548f56844f49ec06d900b01ce427c02583c10472004a0d1d17101ce427c0e0819181b60d6c805415da2e2039c84f81c101b60574805417991ba4ac20b1d2c502b34e1490441078e324b1206dc1a701b504060c8910481b706c408080e7213e45c40a8804b1d1e036c2418485257e4ab4a28819b220a041c0dc808f02c60564001817925625aec37d86ff0db65a8415780a682f35ccc20c896f08b105662419451257e0404073909f01f2056424792b1083205a61e5845a82b3066c882917101ce427c24192bf090a4ab41df815102b1058e0cd910522e2039c84f8483257e121495683bf02a212240acc79905ad04060b1917081cf05648b880e72586142408092be8277036c06a813b1d1d058e961850909064afa0acc101135e039c95f92b90a0e4b0a086c41b256104066cc87cc81fb120495640e7904a05a407380fd1d1e037c4d792b881fb06ac0b440e7a57e05a407e8e8f0346093c882900b02020a6493d8161021a4ac402783b90da608d4118815b248a472c95680e702b104361279105020205a4077829924f605840b294f9044e4db436982250472247c96240fd853249ec95f8161049e44140b4816502f24ac425382270efa058c01880fd2016568495c806507f64ab4086815b0da505e614c927b257e05841dc8037009e05e49c986f3049e4414ad1900b02c612241544179849e4414047829924f605a40b282350472056c92292c5049a05e495c42a9a57e0ee4027803724f60584a08424f861605a2126cd83255905a6154961b057e441493d9171104a514495f8169055209340b1900b036e59849b6835f248a1cfc9628239049d0afe15493e482b749ec118815a855345c41268489093a129c95894cd05320aa20adc15b23950aa695f83b9009e45c40af9451282649ec8058039257e1cfc962823928210a666cc84ca849b038c06d80d525723a3cb308f5684935b347ab422787861184ad092b882d30efc1e383b908c2142495692c525624b0c44684190f7a1cfc2bc8458827b4ab4b18804b258a4ab42478155077658d409e9245077600dc1cc88cf0a8e15242b4840124125044b5180d31ead04f61dd803701ba08dca08410381ee118cadd8e8f006e106c958841f25861244210804b1b32041c0e3813d0dfe05a493d84370006037495381030532188c9624169857e02ac9628003046e0aa20aec49106b504eeadd8f56802745c493d815d00721b3437786c30df205a484f80ff11a6427c8b8927b02ba504c18b92a70276004c050415ba4f608ac11c920919a24b12086c04f26da5a949584009a5723a3c0b780f50ed60024962824d044e0f2495840098ed64ae474780df1b3202ac00491cb06da4afcb5a84cb213d002674792b901560924086815b001104363b592b91d1e02ac958810d07a60f2695683fb07c504369588249021a402c0adc2fd29c1043695f92b91d1e037c01b815b111648240f1810d254d0e16b6c8f568703065488240098ed6037c80583b3079a0f2495f92ad02b60fec1c285410a520024b509381045a48221b6c3b3079a0f4c95892ad06da0fec1c044758a6e61ba230c3b9077e4ac41b892ac80cb0194ad1445d8c0e2212058c24301610d060198340889b08dc070897c888f024427741238d7e1bb4091443f8c2a3efa1dbc43712290ed63a383b50392071c76c43b59de2072c81e4373899644a217dd43321210b4eb58939d2c410ade2d9835884f702dc15685e3088a22f427187dd29161e0c9d0827a856b0a0c2ad428d93ee07cc4e9427f8eae) (ReplayFast.packedGroup 6 0x119c275817f099e1c249954191802e54a20c7c00714e1062602a8368830f180c9d640d5812a077c536855101a905e60ba82aa82e705cc77690f9038643320b9c1731e0206f47a24173837607248b0416f94aa27cc51285d5081105a617884ee80df01bc8a84163838238820aec44b156902e611b803701ba0c7c05c40778c0a01da021cba5172e010c5b784131405010e501815d00862e8c35d93d102dd05760ae8ba68087280c0eb85c7174a010c26887bf08962dea021cba5172e058c5d38169170e00fc2e4804316de4fcc0b7caef29320d320b4ca03172e058c5d385c9008609ec5b793f315dd058e5d2815d972e12fc40593f90fa20d320add6910d76101403041598c2e188428c414f802e121a076c691281203b42e180de827b1a440d28263006904ee35d868082430b743488106823f083431d411985fa24fa06bc5c907d2178c26a8443088a22f4c1d840f081a143c28a823701ae0eec16741118ac6177cbdc410d84be196c14a829e821705bc5a04107802e13ba011c68f00450416a6387c882070f1c3cd4101a1423d640df917281ff03fc08084f109ee2ae2080cacb09d62b0207fc9d3139213a44e340fd84aa13640bf9349268a0cbc3d486451006540a07cc66b08ce53f43fc86990b2a16643e240ef803e02ec0f2973481cf0b0408240e386a2002206fc0cd0bee148a06dc5d507ca10e206cd1b912224a0206ac37d0f65034e2f183ec817f19b418640778b7a01da058c68f02e502ae348825a815312f4b0a40a7a9524f5412083a7097a17f421d829304364f4c03e96ae81431b8422c409b86a602fa04cc04d0241024e3488612811f130c262808880f3063401a40678716032c993401b8d02006c33f40658286052423c81110c31018627d868f0d760dcc441405f850a4e7a01ec4210caa0cc42d640398c0e10b2009c631282900260048013027645c2009c013257e039c84f8039091a123c958805f1eae53e401e405f80264afc073909f0072123c958848d09120024030805f01b6402c0a780d901ae4ae49228419120a5cccb1c86070a8e56c4b1592c480730024073909f007201947ab80d3038a04047474065832a00e4073909f220a071c96181ab007b00246cc8e8f01be037495c83b7248900e60738191213d0026073909f01b6402c07f814f023e004c95f80e7213e00f424792b10912019495c850725860f0c06d900b029e00e40258d990de64e4c004927b117208ac11a82392396482492292c503c6155420e842908ea0ec413e85188013039c84f804b01b6402c01c814f00264afc03292b907861bcc9c9803d091e4ac424494510012000c11b822902c500f600992bf00ca514401e8f5701ce427c06d900b01fe019c37686f900f207141c0406581264ac41e58065007a3d5c00992bf01ce427c06d900b01fe012c6cb809922e2028404797451aaa122425a86ed0de653ac1d4983311da1b9436f876b255a0dac18d8e8f2db20dfc1c1808d07f202e405393570eba2bc204cc06501264ac41e596e88127004c95f80e7213e123c1dc80db1966402a047c0db2016039c84f80a106b5019601e80e700264afc84f80932562123c2008f5701b6402c0328449014203dc07f814f00961b4c04792ad0216233a049c03d0026039c84f80db2016106424697db06b5019601e8013257e036c80580e7213e12d41dc92b106b61064bed403d80264afc03292c30a0e4ae401e83b307720434b5e403d80264afc03292c30a0e4ae4a04850922e2039c246909f01b6402c0a780930802106c21092b1095e02641cd8395119e151c1b592ad07a2113cb2a81030bb600f4882409981ce427c06d900b01fe053c085409381b6402c073909f25ea567c882408f87a20262032c013257e01941d983c32d9a4ae2032c013011e4ac404992b928a20654074910503563a3c60e806501b6402c073909f12fa0266112815b02de0222049c013257e039c84f841f2b1e5b3474783d107b204f2047c01301b6402c073909f011e024c8b894512e4a44140dc835a812710ac07494f919125fb4b598e8f27d6441404d809307965b32049c0e7213e036c80580ff029e012c6cc92b900ca17fc28c888d0a6a14ec08386d280cb039c84f80db2016053c95683fb00c9023e215801301ce427c06d900b01fe053c24496a5255a047c37986df011e4ae4a2894f92fda3a3c045971a811f03b40b4406781ce427c06d98228027039c84f80db201603fc0a7811f00264ae403392c301ce427c0479105038e142c8b8809901b6402c37686f30df21fc424884db09ba4ac41e680a9012627b49d589f68133039c84f80672586023c88281c700264ae406d900b05d2234c3f686ed0de6122424886f925625a4c1e680a924f619fc1848158811f019c96180132572142c0ca917080cf023c0ca808f00ce004c95c80e7213e036c80580ff029e00e48b8809901425c74a5c80030856047c95886f3114e08a411792092bde472a04cc08f00ce039c84f80db201603fc0a7811f06b61bb424486e501323d5c27f819f08025b6474740998132031c280971d00fe331ca09867b08f616cc420408f80ce004c95c84b301ce427c06d900b220a023c8b881b92db60d6c6aa86ed0ce61b9438080ab1eae5a3c0db40ab8372038c0c483ab023255d2047d10500ce004c95c84b302e202ac88284d1011d))))) (q (q (q (ReplayFast.packedGroup 6 0x9640914213869e002435d8007158d08163408819118d07fe26c8432837f1ab42d881bf0cbe54ca0dfc1ff0b5e1ab434780ab075a13bc1a2818d033600d42ee838906f25a9c27f8419085606fcb1b41ff8d5a0eb41a280ab058206540c6819b006a17741c484870cf2078a0fec26901b9076e01582008377002484b86ad2135069e8fb82570f461d443d488fe830711142a741799016192ca0d932482df0f94c44416da2ce3d2cc3681bb286643fa069d3c727f2160a04ad70100b71a3c35c805b04ee28cc52a84d109fe290c2ab8a25091214e423884bd292e0b2c3d8851503b2076c52a8a250baa290cc40884710960c44208880108de1dfcb58983706f61e6ca089529063605ba02dc55708b2001c02d8351253d016e34786b909fe14e417180ab0aae11c446084d10d6605e4341871f2772025419d805b0366099c0558487036a0dec9c88407111a14fc2d780a30166034c48d88010ede05b425888bd143d05b63bf86252d6228b2069ca3501a6289a04ad3b9015611c404a84872722101c0c680b8812b11c42d986831032141422c816d05765c24022809482f3116433b817927720a3cb5381b3253d05e634786130162020c03e82c9050105a600389ec8283532c38294c8824b0d3c00441218bb21f6207dcb67178203ec5e1866d02422eec331811f024a2ee208fcbbf01f62f0c5e081211776047c28d89010ff2249c98791ff0f6e13743b4412589ae23ea090cbc102422a4c08f870f0ed203ec5e184dd135a1eda090c0fb1786249c54993d710164fe43e88bc0823f03ec5e18bb50bda2f049ee880b27f21f4454940fb977228340eb8bc101f62efc35d81eb1776146c40188050d8e1d7ca2684b30d02040618a836481f7001c5e08b272b9220143af8a0d2f422d9a079c9f92e7e27a2011c1310045010624b80f316aa0d3c07d8b1705ba2b2c1538c430bae010412887610d3103ee6038c430baa03cc5aa825d298e062c0c6834f05ba0024c1e8131097619e461d819103de0d041bd803503fa0dbc61c40f3959603ec3ff873501e6310c6208acb0cca5eec5cf40f381e62b2a07dd329188503ce5cf8c430cca0b3418b9583058607bc3e040d5859a5ec205cd5e32ee60d241a385b904c60b944cf402583960092050c25d298901ee08f820d0f921a12020c35d0555008e0fe8040802719e433b80130d7a140403d94cb02420d64011407b80261af42818501030a19e433b8c5500f6208421593b90996367c67f850d1b4101ee28181850a02008c26585bf073d008e23881912772223410282f91b0a159a009c3230cf219dc34786bb0d5a1aa40328013104206b40ca88c906460774337942b05d60c8401180f30acd008e0d681a70a4a0c1432f82df177a008c1b8802129ca086c05c4023895a09ac27f40138d5a004c0bc80130cbe0c8c03286a90d5a1aec34783210cf219dc05081a1036a03cc49b976108e2148427f802308564e6c1ee807b1a5a03542d340a1814203ce2388007015f28ec52a8a25107a290a050c65f064601943478321014224dc09897ca81430ba40a086090b56066cc2885b105720c1421f88d9040614a429d8101000e0f0409286f30f1e15c42bb8547046e1cac10997e8802719dc33c832300ca1a3c277856703060bd415c82e1059605a42d986a90d5a1aec268832105d20c54a94800701e616c42ee85290716345403d8021015e06dc0bb985103fe028422c84190025028607d80a10582151c2a941ff94aa2864a8a8a42814310fc46c823b024a0f14379878f0ae1004e356970f0b6209dc1bd86a92faa2224614843d0026028411688a3157a2b1c56d82d3155503ce29f8609111a06dc25680f32b76322a0c1c5af030614fc27f93b9111a54a20c2c45507dd04ae0958185220502e613a90971e963a1c95092a5017248da0b1c37503fe06f40b141ff9c6206e471f40dd81ba35020c7c2e5006905969a391aa812b155c04a923c828b0594058809306b1008e486841f2812354448a850304be189c0114127828a52e400a408fabf631aa01fca8f150e2a0401f8a8d011e2a0c26a94970f622f6c4df408f811e092435d96be807f2a04543808f151e08e40c7844b007e200c26c965a811f2a1c0938a8d1522135c547808f150a07fc54191ff1516503c9db8a8083ff2a3c9e58a80824f2a4426b8127151d023e5488a8f09ba2a1c0478a8d024f049c540408f89ba19ac54786950ca6119ca7e8a830cc619943bc85f7069a29c4a3e81ff0b0a0dec1c58a8112aa5ac42f7843d14ba02ec15e808f00f61a0a124ca8f150a09245468239007e2a1c23384df031e1fe49f89469150109265438a8509a62a0454794a30cc607ac1a64241800e038a11cca83151e26fc0038a7115362a1a0c7c18f2b922a3a118c1d730c508b68e1923704d23a1a115c323130d01ce12a887d097e1944ac5406f89b208aa013c02700de1424039412fa95e1e9c2ec8927025e0622114c51d045108ae195827e845319cc113c6670c79079624c8042807b00f414b41e3a2ce49cc1af923683bf20649aa415d82ba2a8c2228aaa83a7095434685e3088a0acc9d885cd0fbe1f9c3a587210b461d7c3f083290bd20f841f383eb06ce0b6c16c86d90d4d068e0eb81a2839357c490987628383514c99187b6837f22241d1809a8357589cb00867e834b0b0418c41a385aa) (ReplayFast.packedGroup 6 0x44fc143808323e100ae026804f0056485c20d802f2435020e0268d49013a0d7c26591fa805f013490281ad227e013c02692171a920274286921f093e0c9a015c09d005e0a4c015402f809e4b2c04e80832c3654ec0a5802f1a8602d2041c4250836526c041802f1a8658bc05380b48107109420d949b013a544ca6481430106088414280b4818f0d7c8fd40a78aea0272015c109018e00ac01483f30446029c0a5410980fe01f410d802f028503de014951281eb00a406340e1866e1d9206ecc4b15ba07cc5b24099889611145fb408d8ab2310426c8a56809703dc04c400d80022962002c00903c6001433c92a0800b078c0029167246e00347438037001203840af8677254a08dc1e3804b056608b4ab485292c4d012e11b80e1006e24d436e83c702be03745d8850d0a12023487f929f25465c947a5400d809a012c9008167212d001600291670006078c33c924d0a12004c9204005a2ce078c0048005212e08a40a8804b00120384006821301e90036743822d238608bc0064005a2ce00247438d8501c2078c10981f5045a08a40028fff02120bd408992a102be0034027929d094a5d7a089c2f50225001607082e902ae001400641f583c6459c004821305e607d411480f4842708dc10942298cee19e495283c72541084e33b92a483eb3614027929d094a1a8207ac0e105d20bf47ff81570afd003601b82e901ba1b3c66b800d0e2e3ffc0fa82fd2385026607a80e90941000610980012efa02643b78a5513ca17940ecd819144d02663ae800104262954003977b13ea5edc50440018426295451385cb013208a451e8001089629141f294af0f4e1dfc1fe837b03a70d4c4bb948f0366066cbba4099842602640b48a551436213c42981d2813328241098a55144e172c347809908e213ec0548725308e12f42258a51071e149c38f85df0ce2100a04cca09147a289c1098a4514aa112c3398a1b05aa172c269846707ca52bc3f293070f4e1e943d593f103b2001c3bf945b284e1d7c3d789f510e20ff4a4995630a1e0c5c1df809906c508a6301821306a65b0402d41d383a62742109ca4502b628f41098a1b1412289ca5787ab284e514c4e84213948a056c51e84670d1628244e8821313ea08a40f58a4a8427056c51e89d1148a04c4beb834f1876289c4f295ef024209c45284169842608e411d8168846b11c411a82490b6627b2124c213047708e43038235146a27f4b9f89dd06a6180c02d42138472084c51a97fd0ff24c3c51b83ff27c627f211cc239146628d4516815b146e0ffc0b64239946608e427f9690847328d45158213146e194c5164213846a1a4451a863f0cc6199451789ed05ba271429c8213146607ac2c29327146e53ac2708c5f1462179c8234213842628d211ac235146e28d450789fd047627b43328238847728d411d8a2f0cc608e211dc1eb000e28ca11cd7b5138908d651a8a0f00ea28b2109c66502d105ee50291ff04ed05b6069856c82c334ec38d88d0828317ec04a40ff878e0efc394406180c2035c0eb80ff09b2104c08880d30ebe1ec4405944d097e2a840a08607112a226406987b10a2a0f0c088875f06ca0d9c18a823502c20394c1e939314fe1e74a9084b90ff220f423393f1286a1e320a0c6bd00122a841a7814114fd03fe06b8061008203fc40593f90e0e1a6207fc6a509f24f5c3518ac715622b148ff8ab881f32014409932480c3004406b8061082603e454a855101f503e603080d709b2034c3d8811101fe03e2088c7ab100a160a07fc0110d1e0d4cbeb80d703ae00fc34f807114ea04e482881ad212d03e63af80f901ae03fcc2097cc81ff00fc07f8be881f3035c030944d0966075c0f5813b0ac20c54bee86988023035c00881110d7603e20a0d7a1007d044600880d7022207ac2b0411180c2104c435886703ae136424486990f7e200c40286c70ebe51341b283670786058411a80e52821004603080d70022104c54e81ff01f5004606b868f0a720b8c05584710b6612f400886032d820d4c12e8111075a06b4091818705361cac10b808f010a01f40968703272e5a9c28c821502ba14d438f8628811f019419284ad011e04a2091d305298201940948063126d04461a9977502224c14a06942b02d90446bba8353030e4bd4a59881903c5004606b80f9007e11c42d980610582004407f84d9026903fe173807182f65482008c2c1007e11c42d9868f0a7200441d683392e1e06b403886130282048a038c937019a119440c81d700e103e605584710b661a3c29c96bf22524f4400494c9103209e419980cd118e24da06bc9c301ae271c07c89d3107a018206bc0d70ac203e44e985c903d6273a06bc0ff139e03e44e980611036205c34c88010ff2200c3c294250ede4fc4363811101ae2712088c471139e03e44e9868f09f6611c05484bd0e4a132c01f89cd0d060e3c08840ff81f2056c4e940f99386175407f89c92796271434c80f90ff2273498793d681ff272426b80fe81f31c3c07c40ff869a146c3fc930f0f6e00fa07cc9c9138e1a7407f80f882f74f9cbd04123910a0574140406180c200fc53b83170cca048c402875f2f9a2722091d7fd0ee207ac5634061807e27241098a9705aa0ba443d887f0d1e001c0988ac72d221aec0f580610ac20d343dc8ab90cc604e42cb94e92ea63e74235846902f6)) (q (ReplayFast.packedGroup 6 0x1a44a66814b028653243fa8725156614e407896a7110a227c29a82e305160b1a032c079034206b4032405b8d3a0044b8780d700b60a9404781690bc60232047c0790d22023c19d8538811f0b04bd5812280b75c3c00880e527e6019c26880b300b60acc258806900c2057455b93ef0bc6059202dc0e501ae180c022825d2e1e004403c88c10d2206840d9817d2bc6016c23896a70e564e6c10b808f09960214afd821481cb5c3c22c803500222c0c05c924a81af06b403c4065a736019411940cf8296533441840af8cca5eea03cc0cf29760b9406b834500f20d1406780d7005a52ec17293d127e600440df819b0b7602941fa80ae81af5dd4067c2c1246e02e60088a6d05660182054d355000900d613982c10069023605c800c806b00441568034808f05d42774035811a02c404681ad0152011c01a8273019b1ab483c80cf026a072c0e3807d1e565344874408d815200d4356804704e60044046801d04960c1c0078026811b00d41398691299a0234b47885b01ca03dc0db408da99a02a401a86ad0d220044007869f0c2602ac80e8641099634fc3fa82e3051e22141634035808e035c06683d52fd208cc25193e5299a50cca65818d021e0eb41398345011a00d43fa96a7071258f2066c0d7008e09cc3488065273606340c594b929a21804b61842b084e02040d08345006a09940488389042a0d0c277406581ca5c3c066807d00c903960a4814b00fa03d206bc27301ae03a40d6952681af011c05881950351033e920907903ce072cb8b40478022001c05480010022179402386ad0a9e246c402875f0e8a1fca023c0010022179402386010173060c0b440478022029c02d80472e7e02de4f789f1107a27aa057c8c1291d02a613981a5002101b62fb863280d3035c4e8406786a6061a024c08500cd00a6014874880474d24196859b2e55008628e8226802302a4010892d12520044067804904ee136406981d701ce1d643d8836506ce144c28a87f906360c741e180e527e201a4a0887770aa260ec2294021815e04c403680490d220b741a7983d3086002433c81ef04ee16cc33b84cb015611cc0a68175031a0aac01a8023016e00840c88c4910020deca3a8532816f002400880cf0d5a13640dd900725764b0409c8137020502be00880cf009202bc47088e504ee136406981d70e121d643c987b106ca0d9c289851506360c7407283c32822119c2a884f50f1902be024801100e209da054c0cf0022012413b82d5191902361a2974901720e940c5807880db004406784f102da0122010c0490622303a008c01104ee02bc046858b2e1e11c426880a9149e1a3cc238133299a12f429c87252d4e184c26581450a4e1c7c165838f074258f429a831313c6221403b806d03020c5c4f940118092033c05784710222034c3a087c302da295c3478277002205a427d80b7308e293c09994cd097a1c9433896a70c26149c38f838f0742554cb1e8535100e27cc4f180770041004602480cf015e05b452b8111284e042450c9453002104260578049019e04240b68a5706a6278c2f880108213012406780d3101604443a08471021208d42b98a5704ee029c0a08603149e278c1078671034e2864a4985b313e50426b8794e714ad039e0248311023d033e52180cf01ce2e6c3fc930f2e6e3104347869f267a1ffca2d8c2509be04e4a6d81bb16a20d3c0848bdc81cf2e6c02484710226290c2d98b510cca0c5cc3380e682272f745cd80cf0ff24cf4084d453158d03de199853881cf012419a85d51805033ea988048814f5c3c02d4083835a45ea02fc2dd0a71012602f8a55187e020c5f7817f181a550c3d5870d03ae073409980490f52251462993f10f5e509c3d38785175e60142cf984709f6308c3ea931b10121442041c083032a020c3488049014e031e19f8538816f13ec3c840a794aa075c02f844122ed020e0248083032e2d82041c083014e0d4c5d78a5503ae017c1748317016e1ab41608a6d26c2077c91840b7814e2ebc18b808306a62c6c52a81d700925afc6118adb14da0d84aa840a794aa075c02f8c53175e1b542b78b60810729540eb805f02fa2d840418c530ade2eba041c17d16c22ebc18b808308824fca041ca5500925c3c61181d716360b0453680b7245245244108f2c80bf30fc26c8a5480932ebc52a8c310092017c5f740498092314c618813901060d4c06381d7014d031ec0193e52a2d029e828955516c20c5c0ef908a810730c409c8b1b0106313410781d7014e0124629868f0d3d020e0248c53010630c409c80c70d5a1a3c06782c114da41ea067c4a330061e1a063cc310272012462984df0d1e1a7c1608a6d2109020e0248c5301064f4407340a7858229b4825906f23d20882024cc310092029c34e8139018e60f41a786d5199a0d7484b40c798622fbc6498c3e814f30c45b094db09ee516c39e4049986230fc6498bef04ba029c5b094c702ee075c02440a78ce6536ca2d880d29ad012627b974b26861c242ce8048810730c452a8bef04ee017e0d18c3e809f19ac5c9404d85ba0bfa017c22f03f900aebfb8b910cfd00a6014802b013a00bc26584650526368a017c02900561194014802b00be0274149804f016900a6015802f27d6013489f802b005e4e7c06791f10052013404e94c9018d013e07b97ec805f0134907804d014e) (q (ReplayFast.packedGroup 6 0x32e99896e7086102fe0749355042102f607480b728624d54371810f0d0502de000910f2152071c96a40b5911a078a054c65f08e20dda053d5570029025608480ec811b04740004025804a3b640e190508113000451c85010e2101a659a81f716f1018e5a98c3709322b2202fd50d0011011ea068679016a54343b2403d80be00040c280470cde0a8402393ab06b255c40728da90352055c1ae84172c4e07b4062803d083602ac33e848104c9011e9af804700bf001c0dd405583da0242023c123008e0d6200ac0150001011e047809b00aa065c023833d067202a202ac0f50212048c28c83f307e20114083403d820600f200dc4d91885000e15980030002038c00780a70f92006ca19818d001254340ce8199032645ec74a81f9017a1c740ea803701d6018cbf081832d525c9406c9211047a47346d781e10e65006e07180a70f921a4400080a70cfe006c30980630439014637182408093079401f40018112000402a805f011a1a3c0918145001201244f483330a7202da024c089011a05742688001024600240a2868f009201a4199853913fe014450040698092017c4fc404981120234091805501c60c5c0008665011202340a2812300121a3c9e883330a720124aa58068811b0224000808d012a00d405f82cd062e032c105814301e6134451c9847026629042f383ce81e700043db880b27f24ca403440cb92ca132439d40bf811a000401a805513e1025602f89f9011a022404a80cd02960e241bd8691011200044fd85d5062220043bf95d1017e05a417182e50279025604680890002010c28d87f9261e025450084d70ae6503c0bd8168812b000402a89e70cca025404640bf800201544f386650a7202564ff865314010236505800100aa27dc332808d149a146c3ff8735051a560a046c05513ee0c5c16680010cca022400f81ef14520bb439c94a68113022400786e300020154044800f011a27dc33295c90ffe1cd4505958310021dbc034828d0566293400180a714521f24a6e8543303102360008055011a199401a89f0811b0004044800f0dc617842e497fd18ca20043fc876f261e5d1c4ff988b0ac657d44fd4089817e017c044818901f50226000805500be03ca02ac075012a017c05f808d124e17ec044805506a9023602f80bf011a015602a80fa811b1a7402f836906aa17ac044970f01ae0ab404640bf80be000450e80351425025602f800100ea2844509883d01f501d61a7800905ba1a440038123020d017e034800104aa017c03a8a0b0ece4e8a03ac00100ea18fc322960718c101d600080752f6a2802044d70f0129017e00082550fa21fe49f8933d28a60ca41658641140227eca5789fe809300044ef89db107a2782010c049019a032c044853f0486019a006c69100bd0006513813f149602fc5048001001a083c109800d0cda1a240108068841f289c05f8a0900020034107821393ea1b54522817708bd083e50483170ca2190c006866d148a119c94c9333101a1cd4a2d955306b60bba0ecc35d05120ad209fca09001a19b409f93b5101e274415985e10ede076209fc0bf141204fc4fa820f10164f1c05f8001001a1b545228177144e4a64a0c420f801a4a643db413f93a2003433682e9062e1ff44f2813f2daa007a09fc0e704ba0334006814314a2179ca1e82a5002203b405d40bf941200343368853143602fc9da880f1016204c34d876f0e961d7c09f8068841b1b8c00440bf801a282450d80bf14a2179cb068068817f003409b8143041602fc18a868313a2070426e84bd147907f65a9831717390046c068010801f181c007404b809600420c2c185002101ee03d801083eb0e44008415b82b600420acc159002104f609e8010827704ec00840ed81da004206fc0df002103be07780108093012400841f3854600420f5c29d0021079e9fd801080bb017400841e3b0ba0042036c06d0021002e0058010817702ec00841df915200420e9c8790021072e3e38010837f25bc008405980b20042065c0cb002106ee3038736813f181c04f41a9886e00420d3c64d002106963758010832f1984008418f852200420c3c4c70021018e30380628307181cbb54181847e004200fc01f002105f6484801082eb0834008416d98be00420b3c1eb002105962e1801082bb5a440084157aafe00420a8d1ff0021052ea3e8010828b5c04008414384e200420a0c585002104de2be8010826b0af400841238d76004208fc62f0021044e3168010821f18ac00841098c4e0042081c623002103de310801081eb187400840f18c2e0042073c5f9002103962fb801081af17d400840cd8bb6004205cc591002102be2c78010814f181c982409b8c620042047c457002101e622a801080ef18e400840678c6e0042032c63b0021016e00c94b5071900d626b816c804f2c640f98ae4801f003c160800f260a180c1a9942b004e023c053402786a601e4013865f0342545a013d3f309fe003c982801111821a442d987c9004e00d42ee864900ee0fc4277804585c6063a01ac69118fa57ec04d402780c61a0a007c6910022003c1a9860327e609740338045118225dc0e982e30e56016c27f96a5085e157c2ee400f806a1a7400880070172003c00689d7137a02bc4ea400f8022000c00780650d5a035c01381ad0199009e356801d04960c1c01340d78156) (ReplayFast.packedGroup 6 0x1a14b0d803d25a9001600180070056051426284c32986140405b8047011200140c78042800b56ec0d08004808f000c023405fa95e2b2201cc5d90f0100ae0038691000600ac09183270a0200e40b88047abce50acb8a805880731a4401c833f020d00e628080011a5656ec34880170906017a015c001000e000c0288125007201e402385012d9a10640b393d102da530c01581ab03da0874036c18d012207a2023c007000600e40ae8a3900f2014426294c3008e00f4a5b40398006001c072808d02ba01b4262835d01b200e2046c0510002530c04695bb036a067c0b0408d8a020144348848308f621a402fc1b7066613ba028c1ad0011008e0259430800f000c00384c509fe008c028805f28560bacaf3971500ca069c09b88ab014602ac0d684812346099202fc00709fe008c02894c301190146001815d00bd011e001818f06b900e60c780648047000c27f815d2986000405b8023032a0092011d4c3000613fc0ae80b7000e000497a871c801f0054a598088800f000c27f8691064e0004003800f2e2a06541da400f824629e400a80470111001e001812314f213fc348832700021a4400b84ef0666082484d910302560714b8a8f528007001c001803914fa000c01c803f0002003cba3880d28b6536c55f89650416008c34e86e3059a2034a2d869d092631b44658ad68007000c0074039801e0184001c69d000e1b8c0014023801e1a74028400f800e026404f800f00460b5400081c900c1003e0078038813f02640078039001a008c0c485e5055a5cfc0a3854e81330264007c00f013e1b8c0018060813f003c371800315b9026637180e280d32d9456e8bb3059a0c5c0348c4b0586025e39a875b2f9a0002034c20d16ca2ecc18b8d6d012e01a4000801f03ae455c8f4819523460802034c01f2de214e4034409796ca2ecc05583592ead01a65f98c33001a310ca5787ab284e20e201cc051007201a45ce9815012e11740a48007000207f404f81bb03ae413204bc00d08962e74c0a8001184e025c347869f018e42e435690bc812f137c0004069807201a45ea800d075e0002034c023001a01a40c481a3000101a600685cb08964f84a574039800e01a404b84fb001a00e42258098807300e4392409989f61a3c05f80010d1e4a3cc23853900d602c487b81bd22b900e6000809f08ba06ec01c82fb02e5025e06f95d90132000403481d7012e001c8f481ad0de249d206fc099000201a406f84d909c6306206fd5d90d1e4a3c05fc4cb308d01a601183170002075c006844b0b961b040c483af000e2d4a006c00d0002037c07d80691822008c16a80bf03922ab205fc00d00d202fc60840df801a01a4608800f017f02fc0ad8768817f01a40068c11017e003c07d80010046068c60240bf801a01a46088c050002008c0d180fb02ce048c6048115024a2cea006c0bf00d22e0c05f806901d203ac3b4800d167a01c4000400d81be003407d40eb817e01a460380df01f61fe49f8965f02ee03ac16686d5167903ae05f8069180e037c07d860d0cca01d459e40df81d21fe499e80de81d302fc034846d0d31037e05f80691706514c55740bf804602fc0ad876902461a3c00087b90272075c00481ad20bd02fe00780fb017e0002063c139214501a606f8061000201a4272803501e62c1a034c0e904ba037c01a80c7298e000403480de818f00040eb80df09ca03e43af8367054a1c3401a80eb01d21a440bb81cd039e2de409c80b30ed2031c0e940f381f21b2439385d70bde2ea415382532e9e1e04a3f9423101609bc08b93f90dba146c38996ac81d7000406f84e5048d03a6079803f01f603cc06f80e901d503ce07d88af01bd03a606f80fb0dae1b4435b8b7d16ea137407440eb8d6a05e206fcaad01be2e0407980fb2c1a07042f380ea81e72e0407987b709ae3012079c8110e1603cc16e869117021a7400086d503ae05dcba585390ed103ce5c08b3b000213942d440eb8bda13746058bf701d305443b440df8d3a08345c0974710161d2c34e86e301be000c55640df869e0b4206dc68102b21a0a060c67702820c0a037c0cd0719010e02180008037000494c801a80875c7401240238002008c037800f0086030446080db16da2c7c54d8b6881b7036c2098b2081b7172433294ed113a05fc3ef8b8507265f04c1640c1800e01ba021c06f00860002037c02302ba056c27f402380de008c0078001018207fc20980fa818300045b680bf873a0182037c0010046010e0078b73173a01bc01f402380020574091814502ce13ec021803f017e2e4c5c08b9d01be008ca57814301b603043d382830d362bcc9908125164502fe0b38043007e174c0a2815d09f6134409186010cc602fc1a981d701c60cd4402875f06ca0c5433f822b01b1037e0ae84fb028a048c5c98b81173a2eac011812f02420d4c57940db826e05b420c8064817f198c1188aed15d2528c575402381b64eac26880bf000205fc01140dbad7e4eac26880010ed2036c06f8b9281b7036c00040df87b62afa05fc00102fe02fc5c094af0f56509c3f0803e81b307ac057818e817f119c000817f2756134416a84cf0e761e4caa495f911ad02f60af8155209d00960128710816f00041da8015017a03a405b943103ba1b8c04280bf0226050409b80f101ee005c07484ab02d6037c08697ed177a)))) (q (q (ReplayFast.packedGroup 6 0x9c00b802e804f000c005983901261a5c4009475171220143af88030d8e1fe49f8849903e201fc0008231289a009c07f816507be01e43ed97cd063a504200fc11b0016024c34b87ff0e6a2004a3a801f093200c407e8000803f00bc0058093002f03540244011802e121a007c003001e19dc09b80b9028219d42b18011003e2b2401b8bdf0dea0d3c026819b2eb100de0018137187a179c0a08c370ba6158c1ab941d0f7614bc019c37b0115007ec1e808b06f61ca461a834d0da22f62008c003002200d400780af028219d42b1801f0262022c060837b0cb20b2c00696e7110e056425f864304a2203c40594750e960ca454f97a517c9007e001800f0066050433a811301e203dc00181a50115004600786773079003e0018137028219d4089810f01e2158c00784d7006a470400f85e70cd2503c407880b102251d439794250e961c2c3f7854d071e082c00880010b520122008ca7d16b2174c01b8011165a514c591403795c64c5ca1183df07d202cc21a8b428023000c26b825d0022000459180b303ae0744099813927722d2200fc03516ba00d456b8c450a5a2eaa007c01f001e30f200fc561003e2d3c61a8cc91589007e33485e729ee2404ab3400f80c61eec9879299281d002e001803d00ae003c02394530e9e1a6c3bf82550016052c1bd801f03de0504066800d0bb200e41368055054a039c033843d006e0ff2007c0030d22002c0a0801f019a003c09485392d560b74a79400f8006002c00f8007008606b4085800e806f0f9401d400b806e00f402b803b0016014c021804728a61d443d480808017002c18a803700f660f4023407b8076002c18a803700f600f42e9805728a61d3c3a894750f5212f4098812901162acc2b1837b001a1344297864328d1010e0038195010d002e0218037007a02340058046811b015ca2987510f52014c01d8081a95e0032021c003006e00f402b8471097a16cca948047111a514c16a816d095a1d34021813328b60204187403780f6015c01b808d0cce0c5c04b95828127198c332802a81230124590404f8cda013a034d4531739003e00780688037003c00d4027801e009a047c00f1471023600780dc8083003c020408b801e0642044c00f07fd005e0078016810f003c36a4085801e519a040c00f28bd01fe00788ee80fb003c475407b801e312a03cc00f164901be0078bd680db003c60a405d801e140202dc00f0a0501660078b9480af003c5d94055801e2c72029c00f1865011e0078bf28087003c628403d801e2b7201dc00f188500de0078b648063003c597402f801e29fa016c00f17cd00ae0078b5a8053003c01481ad07fe4b0a014c00f07fe51e40004025801e0d62010c1b12d4d007600f8141048a1a0a00ad8372821003e001815b028a007400a800f06a9007600a800302ba048c06b84ff003a07cc33e807d01b10076001812302ba13fc06b84c50986063c06c8065030a19fa00ac003024600549e880e2802b000c0918355000e0014102400f8006048c1a98007000a0b741a79447032a1a040fa834a8017001c16e834f032a5cea003c0010006001c27f815d001e0d7400594eb02da007400a95bb033e34aa00ac003000e13fc0ae800f06ba002ca75816d003a00540008d2b066e114200ec0cf012600c48dd808500de059200ac003000a001c27f815d14f2003c005848529d600a400081af072e0ae400a8081010e0ecca5980c90daa058c00e808b03b600dc01781d7225d0056001800f000e13fc0ae8a7902fa06bc00588db017612141c6802d0066032403f807d0406005419f833726b21d9200ac003001e001400384ff02ba05f40d786910016236c05d838d005a0324b73835d04ba1b5440c80da8017000c00384ff000a002c0008487299a066c0d9812a801f000c003800509fe057402194eb02da00040108025002a003c050940d024e01fc0f3803d043d008600083970055002e0ae8016800f0014003800b0a02008401d8043802e011c243403b80420014003800b0a02000c01d8042808f53340cd80148087010c2d980468087029c0c68042808f03942e080ef0169010e01e80a70316029420381e2807b0984171953480770014003800b002d0086002800700161404001802106ba030c09a805880430014003800b0a02000c010983d06ba1a0c0728137028202bcb00817500ba032c09680c5052601542434021800a001c00585011472586c04e800301ca00041ae827304ba00f433b8053008604c40cd94e1025a04642828105044a008417b8387003a032c01d883303663a2c1a680ad017a14aa021c67700a61a44001835d000a011c021405386ba000c0ec814305260162023c505032211fc15b404381ca017414380bb030e032c0548486807b000c0728005024a072c0df807b0a0a032c096814e8017000c07280010d220574091814502ce4f4409d84d10f7219f409281bf2c4e2e4440c8505043207b4bc2805b00da121c0a681b503f6162402b805303722164428897c800f0014348800300f2023c003815d024605140b393d102761054162867d037e589c5c8800b03da098c19e8446800f000c00080050a02001c021809b023e1a14b0d803d0049010e0038a390a02000402180471a5600f407040478d221a7a021c50100020224015d3e5040d001e51c85010006001404a80ed0206) (q (ReplayFast.packedGroup 4 0x7eb53837b2ba2003200bc01100820034005808501a61ec441e806d17b60002008c00d001600241888041107a003c402875f0ff24fc4200800103ae104c0b7817700220056080812880230004020800b00de021c02c801100c1002600a80090002075c0128082802b000c00b8009069e000400f806103ae03942eb801509ca00d407c875f06ce0a9400683110f7e20043fc843d28ea4c3c03b80652e6e03342b18090802b000c00b80610bae007c07284010002075c004834f008213643e880d30f7e20043d8843d28ea51340e584b30046004600181d70bae13643df80d30f6251341e187d10ff24fc4400877f02221d7c03897cd0636004403e807f063a1e34a578014804701e4a7d8048802f000c00f80e51b52008c2598017030211c4307840a802f000c02e801f004612cc01380070096005a013c00b00365292011c01f003600040eb8023004e01448cc4027897a0172011c0032602008c8ce401f80b600a200bd3550d0100460ea82b106cd003e008800f0016158c00b867500661ca200bc0030022003c020800b0cee05040008413307a00b2008c003001e002c020814101261a5c402875f100251d42b1801100560124bd080008023000c005814101261a5c3ff8735100251d433a80f70ac61ca41bd8011023604b40ba80d1003e) (ReplayFast.packedGroup 3 0x4e0048005000e003c012801b002a04a429c80131b4500560048005000e003c17084bd02521c7c0099846800f001c000401183ae03e43af8014800f00240078005025220649aa84bd08e2009400581d702a633fc02d84cb09de4ee4035842b126d001600680050016004447c804f2666202c9e3874b000e005c0398068802f003402f8abe800f2f7c3498bd4800b002400391e9000a003c02186f10d0500460058011001200140078001011e075c07c875f2f7e0d92008c00d06221fe498780170016264c0088bcc802f00d40054011915e2e32005c01700220024005800f008204a418a80010112075c088875f06c9))) (q (ReplayFast.packedGroup 2 0x16c0ef83a10832108c215816f003a011400c81770042028a00ac01300020024007800500162c8cb9b88130ebe04a418a97cc802701d4003c013001600d400180050026001c0a8800b002a2a5c5b687d10e620c0200ac8af17321b4401f40078026001c002800b0262003447185d5062220043bf801f0c15) (q (ReplayFast.packedGroup 1 0xe00d80010016075c00a80030ade2e72001c0130006002c4a287a9000200240078005000e1a4423884bd025202ac29c871f095612b4282800d05c6) (ReplayFast.packedGroup 0 0x2c004800f0006001400084e50021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36168 : (runProg 6 (evenMask 217) (s36168,get4 s36168 0) p36168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h48 h64 h78 h79 h86 h91 h96 h106 h110 h112 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R Z7129 u30 30),(R u1 Z4 1)⟩,⟨(R Z911 u86 86),(R (R (R Z4958 u79 79) u91 91) u109 109),(R (R Z7588 u30 30) u31 31),(R Z911 u86 86)⟩,⟨Z1977,(R Z5679 u102 102),Z1977,Z1977⟩,⟨(R u117 Z2846 117),(R Z6730 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4160 u86 86) u109 109),Z7232,(R u68 Z170 68)⟩,⟨Z1158,(R (R (R Z5090 u86 86) u91 91) u102 102),(R Z7703 u31 31),Z1158⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6046,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z6833,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4350 u91 91),(R Z7356 u30 30),(R u1 Z392 1)⟩,⟨(R Z1337 u122 122),Z5234,(R Z7847 u64 64),(R Z1337 u122 122)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),Z6318,(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3441,Z6935,Z3441,Z3441⟩⟩,⟨⟨Z618,Z4618,Z7463,Z618⟩,⟨Z1735,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1735,Z1735⟩,⟨(R u124 Z2700 124),(R Z6532 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3677,(R Z7036 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4058 u79 79),Z7158,(R u65 Z24 65)⟩,⟨(R Z968 u91 91),(R (R Z4993 u79 79) u102 102),Z7625,(R Z968 u91 91)⟩,⟨Z2013,(R Z5745 u126 126),Z2013,Z2013⟩,⟨Z2896,Z6748,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z219 65),(R Z4196 u91 91),(R Z7257 u31 31),(R u65 Z219 65)⟩,⟨Z1180,(R Z5114 u86 86),(R (R Z7736 u30 30) u31 31),Z1180⟩,⟨Z2226,Z6112,Z2226,Z2226⟩,⟨(R (R Z3233 u31 31) u64 64),Z6871,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4398,Z7398,(R Z464 u42 42)⟩,⟨(R u124 Z1435 124),(R (R Z5319 u91 91) u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6358,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3528,Z6959,Z3528,Z3528⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4690,Z7490,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1802,(R Z5494 u91 91),Z1802,Z1802⟩,⟨(R u53 Z2731 53),(R Z6584 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3733,Z7055,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4098 u79 79),Z7182,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5031 u79 79) u109 109),(R Z7649 u30 30),(R u68 Z1006 68)⟩,⟨Z2033,(R Z5834 u109 109),Z2033,Z2033⟩,⟨(R u57 Z2916 57),(R Z6778 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z310,(R Z4246 u126 126),Z7285,Z310⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5164 u86 86),(R Z7766 u30 30),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u124 Z2278 124),Z6174,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩,⟨⟨Z523,(R Z4492 u102 102),Z7421,Z523⟩,⟨Z1487,Z5369,Z1487,Z1487⟩,⟨Z2609,Z6424,Z2609,Z2609⟩,⟨Z3579,Z6986,Z3579,Z3579⟩⟩,⟨⟨Z712,(R (R Z4907 u79 79) u86 86),(R Z7521 u64 64),Z712⟩,⟨(R u4 Z1834 4),(R (R Z5530 u102 102) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6642,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3784,Z7074,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4126 u86 86),Z7204,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z5061 u86 86) u102 102),Z7673,(R u117 Z1067 117)⟩,⟨(R Z2081 u112 112),Z5978,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6801,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u4 Z351 4),Z4297,Z7320,(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5204,(R Z7807 u64 64),(R u121 Z1271 121)⟩,⟨(R u48 Z2409 48),Z6270,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3378,Z6914,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z566 4),Z4536,Z7441,(R u4 Z566 4)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5413 u126 126),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨(R Z2665 u123 123),Z6484,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3620,(R (R Z7008 u31 31) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4929 u79 79) u109 109),Z7559,(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R Z5565 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z6702,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3829,(R Z7106 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R Z7135 u30 30),(R u1 Z11 1)⟩,⟨(R Z916 u86 86),(R (R (R Z4964 u79 79) u91 91) u126 126),(R (R Z7596 u30 30) u64 64),(R Z916 u86 86)⟩,⟨Z1988,(R (R Z5696 u102 102) u126 126),Z1988,Z1988⟩,⟨Z2872,Z6734,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z174 68),(R Z4170 u86 86),(R Z7237 u64 64),(R u68 Z174 68)⟩,⟨Z1164,(R (R Z5096 u86 86) u91 91),Z7712,Z1164⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6842 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4362 u91 91) u126 126),(R Z7365 u31 31),(R u65 Z415 65)⟩,⟨Z1349,(R Z5254 u102 102),Z1349,Z1349⟩,⟨(R u48 Z2461 48),Z6326,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3462,Z6939,Z3462,Z3462⟩⟩,⟨⟨(R Z624 u14 14),(R Z4632 u109 109),Z7469,(R Z624 u14 14)⟩,⟨(R u106 Z1746 106),(R Z5460 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2705,(R Z6546 u30 30),Z2705,Z2705⟩,⟨Z3689,Z7040,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4065 u79 79),Z7165,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R (R Z5001 u79 79) u102 102),(R Z7634 u31 31),(R u4 Z976 4)⟩,⟨Z2020,(R Z5795 u109 109),Z2020,Z2020⟩,⟨Z2901,Z6753,Z2901,Z2901⟩⟩,⟨⟨(R Z250 u14 14),Z4210,(R (R Z7264 u31 31) u64 64),(R Z250 u14 14)⟩,⟨Z1186,(R (R Z5132 u86 86) u102 102),(R Z7742 u30 30),Z1186⟩,⟨(R Z2236 u123 123),(R Z6130 u30 30),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3245,Z6876,Z3245,Z3245⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4405,Z7404,(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5331,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2560,Z6378,Z2560,Z2560⟩,⟨Z3536,Z6971,Z3536,Z3536⟩⟩,⟨⟨(R u78 Z692 78),(R Z4702 u126 126),Z7499,(R u78 Z692 78)⟩,⟨Z1813,(R Z5499 u91 91),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R (R Z6600 u31 31) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3739,(R Z7059 u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4106 u79 79),Z7189,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5042 u79 79),(R Z7653 u31 31),(R u68 Z1013 68)⟩,⟨Z2042,Z5859,Z2042,Z2042⟩,⟨(R u57 Z2921 57),Z6782,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4254 u91 91),Z7294,(R Z329 u79 79)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z5170 u86 86) u109 109) u126 126),(R Z7776 u31 31),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2318 u46 46),(R Z6194 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,(R Z6900 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4499 u102 102),(R Z7425 u31 31),(R (R Z544 u79 79) u91 91)⟩,⟨Z1497,(R Z5388 u126 126),Z1497,Z1497⟩,⟨Z2623,Z6440,Z2623,Z2623⟩,⟨Z3589,(R Z6991 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z720,(R (R (R Z4913 u79 79) u86 86) u109 109),(R Z7529 u30 30),Z720⟩,⟨(R u68 Z1848 68),Z5538,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6654,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3791,Z7079,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4134 u86 86),Z7212,(R u4 Z158 4)⟩,⟨Z1088,(R Z5067 u86 86),Z7679,Z1088⟩,⟨(R u57 Z2097 57),Z5998,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3010 57),Z6816,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4308 u126 126),(R Z7333 u30 30),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z5210 u91 91) u102 102),Z7821,Z1288⟩,⟨Z2413,Z6286,Z2413,Z2413⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z581 68),(R Z4548 u126 126),(R Z7447 u30 30),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5420 u91 91),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2670,(R Z6492 u64 64),Z2670,Z2670⟩,⟨Z3635,Z7016,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R Z4938 u79 79),(R Z7568 u30 30),(R u65 Z849 65)⟩,⟨(R u53 Z1885 53),Z5577,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R Z6710 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3833,Z7110,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R Z7143 u31 31),(R u1 Z15 1)⟩,⟨Z938,(R Z4970 u79 79),(R (R Z7604 u31 31) u64 64),Z938⟩,⟨Z2003,(R (R Z5707 u102 102) u126 126),Z2003,Z2003⟩,⟨(R Z2883 u64 64),(R Z6739 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4182 u86 86) u126 126),Z7245,(R u1 Z186 1)⟩,⟨Z1169,(R (R Z5101 u86 86) u91 91),Z7721,Z1169⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6850 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4367 u91 91),Z7371,(R u65 Z427 65)⟩,⟨(R Z1366 u31 31),(R Z5277 u109 109),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u48 (R Z2476 u46 46) 48),Z6338,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,⟨Z3489,Z6944,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4644 u109 109) u126 126),Z7476,(R u78 Z680 78)⟩,⟨Z1777,(R Z5477 u91 91),Z1777,Z1777⟩,⟨(R u124 Z2710 124),(R Z6560 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3696,(R Z7044 u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4074 u79 79) u102 102),(R Z7172 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z5007 u79 79),Z7640,(R u4 Z984 4)⟩,⟨Z2024,(R Z5812 u126 126),Z2024,Z2024⟩,⟨Z2905,Z6761,Z2905,Z2905⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R Z4222 u109 109),(R Z7271 u64 64),(R (R Z277 u86 86) u102 102)⟩,⟨(R u32 Z1196 32),(R (R Z5140 u86 86) u109 109),(R (R Z7753 u30 30) u64 64),(R u32 Z1196 32)⟩,⟨(R Z2241 u123 123),Z6148,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3258 u123 123),Z6884,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4416 u126 126),Z7409,(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1473 u31 31),(R Z5352 u102 102),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2582,(R Z6398 u64 64),Z2582,Z2582⟩,⟨Z3543,Z6975,Z3543,Z3543⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4714 u126 126),Z7505,(R u110 (R u78 Z696 78) 110)⟩,⟨Z1817,(R Z5505 u91 91),Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z6610,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3759,Z7066,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4114 u79 79) u126 126),(R Z7193 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z5049 u79 79) u126 126),(R Z7658 u31 31),Z1023⟩,⟨(R u48 Z2050 48),(R Z5868 u126 126),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2928 57),Z6787,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,Z4278,(R Z7298 u31 31),Z334⟩,⟨(R u57 Z1244 57),(R (R Z5181 u86 86) u126 126),(R Z7785 u31 31),(R u57 Z1244 57)⟩,⟨Z2401,Z6214,Z2401,Z2401⟩,⟨Z3353,Z6904,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4507 u102 102) u126 126),Z7431,(R u4 Z551 4)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5393 u109 109),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2645,(R Z6453 u30 30),Z2645,Z2645⟩,⟨Z3595,(R Z6996 u30 30),Z3595,Z3595⟩⟩,⟨⟨(R Z730 u31 31),(R (R (R Z4919 u79 79) u86 86) u126 126),(R Z7545 u64 64),(R Z730 u31 31)⟩,⟨(R u68 Z1857 68),Z5554,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z6666,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3799,Z7084,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4143 u86 86) u102 102),Z7216,(R u68 Z162 68)⟩,⟨(R Z1101 u30 30),(R (R Z5073 u86 86) u91 91),(R Z7687 u64 64),(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6010,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3014 57),Z6821,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4314 u91 91),Z7340,(R u68 Z372 68)⟩,⟨Z1315,(R Z5218 u91 91),(R Z7831 u64 64),Z1315⟩,⟨Z2417,Z6298,Z2417,Z2417⟩,⟨Z3415,(R Z6923 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z590 68),(R Z4592 u109 109),(R (R Z7452 u30 30) u64 64),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),(R Z5427 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2687 u60 60),Z6502,(R Z2687 u60 60),(R Z2687 u60 60)⟩,⟨Z3642,Z7022,Z3642,Z3642⟩⟩,⟨⟨Z877,(R (R Z4944 u79 79) u109 109),Z7575,Z877⟩,⟨(R u117 Z1909 117),Z5583,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z6719,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3854,Z7116,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4050 u79 79) u86 86),(R Z7151 u64 64),(R u65 Z20 65)⟩,⟨Z956,(R Z4975 u79 79),(R Z7617 u64 64),Z956⟩,⟨Z2008,(R (R Z5730 u109 109) u126 126),Z2008,Z2008⟩,⟨Z2891,Z6743,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z212 65),(R Z4187 u86 86),(R Z7251 u30 30),(R u65 Z212 65)⟩,⟨Z1176,(R Z5109 u86 86),(R Z7731 u64 64),Z1176⟩,⟨Z2219,(R Z6098 u64 64),Z2219,Z2219⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6863,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z436,Z4385,Z7390,Z436⟩,⟨Z1396,Z5302,Z1396,Z1396⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6346 u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3498,Z6953,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z684 78),Z4676,(R Z7482 u64 64),(R u78 Z684 78)⟩,⟨Z1789,(R (R Z5483 u91 91) u109 109),Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,Z7050,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4086 u79 79),Z7177,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5021 u79 79) u109 109),(R Z7644 u30 30),(R u4 Z990 4)⟩,⟨Z2028,(R Z5827 u109 109),Z2028,Z2028⟩,⟨Z2909,Z6766,Z2909,Z2909⟩⟩,⟨⟨Z302,Z4234,Z7280,Z302⟩,⟨Z1205,(R (R Z5157 u86 86) u109 109),(R (R Z7758 u30 30) u64 64),Z1205⟩,⟨(R (R Z2266 u42 42) u60 60),Z6162,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R Z3263 u123 123),Z6890,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z512,(R Z4480 u102 102),(R Z7414 u31 31),Z512⟩,⟨Z1478,(R Z5359 u102 102),Z1478,Z1478⟩,⟨Z2602,(R Z6410 u30 30),Z2602,Z2602⟩,⟨Z3570,Z6980,Z3570,Z3570⟩⟩,⟨⟨Z706,(R Z4730 u126 126),(R Z7513 u31 31),Z706⟩,⟨(R u4 Z1827 4),(R (R Z5524 u102 102) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z6626 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3763,Z7070,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4120 u79 79),Z7197,(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R (R Z5056 u79 79) u126 126),Z7665,(R u53 Z1041 53)⟩,⟨(R (R Z2077 u102 102) u112 112),Z5958,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u121 Z2941 121),(R Z6792 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4291,Z7305,(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R Z5186 u86 86),Z7797,(R u57 Z1253 57)⟩,⟨(R u48 Z2405 48),Z6242,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3372,(R Z6908 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z560 4),Z4520,(R Z7435 u31 31),(R u4 Z560 4)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5406 u126 126),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R Z2660 u123 123),Z6462,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3615,(R Z7001 u31 31),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4923 u79 79),Z7552,(R u48 (R u32 Z777 32) 48)⟩,⟨(R u68 Z1863 68),(R Z5560 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z6678,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3808,Z7093,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4156 u86 86),(R Z7228 u30 30),(R u68 Z166 68)⟩,⟨(R Z1151 u31 31),(R Z5082 u86 86),(R Z7695 u30 30),(R Z1151 u31 31)⟩,⟨(R u121 Z2125 121),(R Z6026 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3097 124),Z6827,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4334 u91 91),Z7350,(R u68 Z379 68)⟩,⟨Z1325,Z5226,(R Z7836 u64 64),Z1325⟩,⟨Z2421,(R Z6310 u30 30),Z2421,Z2421⟩,⟨Z3422,(R Z6931 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z612,Z4606,(R Z7459 u31 31),Z612⟩,⟨Z1706,(R (R (R Z5446 u91 91) u102 102) u109 109),Z1706,Z1706⟩,⟨Z2693,Z6522,Z2693,Z2693⟩,⟨Z3671,Z7029,Z3671,Z3671⟩⟩,⟨⟨Z888,(R (R Z4952 u79 79) u91 91),Z7580,Z888⟩,⟨Z1931,(R (R Z5672 u102 102) u109 109),Z1931,Z1931⟩,⟨(R u117 Z2836 117),Z6725,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3873,Z7122,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R Z7131 u30 30),(R u1 Z8 1)⟩,⟨(R Z913 u86 86),(R (R Z4960 u79 79) u91 91),(R Z7591 u30 30),(R Z913 u86 86)⟩,⟨Z1982,(R (R Z5683 u102 102) u109 109),Z1982,Z1982⟩,⟨(R u117 Z2847 117),Z6731,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4166 u86 86),Z7233,(R u68 Z171 68)⟩,⟨Z1160,(R (R Z5091 u86 86) u91 91),(R (R Z7704 u31 31) u64 64),Z1160⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6050,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6837,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4352 u91 91),(R Z7359 u30 30),(R u1 Z395 1)⟩,⟨(R Z1338 u122 122),(R Z5247 u102 102),(R Z7852 u64 64),(R Z1338 u122 122)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z6320,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3445,(R Z6936 u30 30),Z3445,Z3445⟩⟩,⟨⟨Z619,Z4620,Z7465,Z619⟩,⟨(R Z1736 u42 42),(R (R Z5453 u91 91) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2701 124),(R (R Z6534 u30 30) u31 31),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3680,Z7037,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4060 u79 79),Z7160,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z4996 u79 79) u102 102),(R Z7631 u64 64),(R Z969 u91 91)⟩,⟨Z2014,(R Z5748 u126 126),Z2014,Z2014⟩,⟨Z2897,Z6749,Z2897,Z2897⟩⟩,⟨⟨Z225,Z4198,(R Z7259 u31 31),Z225⟩,⟨Z1181,(R (R Z5127 u86 86) u102 102),(R (R Z7738 u30 30) u31 31),Z1181⟩,⟨Z2228,Z6118,Z2228,Z2228⟩,⟨(R (R Z3234 u31 31) u64 64),Z6872,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4400,Z7399,(R (R Z465 u14 14) u42 42)⟩,⟨(R u124 Z1436 124),(R (R Z5325 u91 91) u126 126),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6362 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,Z6965,Z3530,Z3530⟩⟩,⟨⟨(R u78 Z689 78),Z4692,(R Z7492 u31 31),(R u78 Z689 78)⟩,⟨Z1803,(R Z5495 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2732 53),(R Z6592 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3735,Z7056,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4100 u79 79),Z7186,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5032 u79 79) u109 109),(R Z7650 u30 30),(R u68 Z1008 68)⟩,⟨Z2036,(R (R Z5837 u109 109) u126 126),Z2036,Z2036⟩,⟨(R u57 Z2917 57),Z6779,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z317,(R Z4248 u126 126),(R Z7286 u64 64),Z317⟩,⟨(R Z1231 u86 86),(R (R Z5166 u86 86) u109 109),(R (R Z7767 u30 30) u64 64),(R Z1231 u86 86)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6176,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3323,Z6896,Z3323,Z3323⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4496 u102 102),(R Z7422 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨Z1490,(R Z5371 u126 126),Z1490,Z1490⟩,⟨(R Z2610 u122 122),Z6426,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3581,Z6987,Z3581,Z3581⟩⟩,⟨⟨Z714,(R (R (R Z4909 u79 79) u86 86) u102 102),(R (R Z7522 u30 30) u31 31),Z714⟩,⟨(R u4 Z1836 4),(R Z5531 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),Z6644,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3786,Z7075,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4130 u86 86) u91 91),(R Z7205 u30 30),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z5062 u86 86),Z7675,(R u117 Z1069 117)⟩,⟨(R (R Z2082 u102 102) u112 112),Z5982,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2951 57),Z6804,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4298,Z7330,(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R Z5206 u126 126),Z7809,(R u121 Z1279 121)⟩,⟨(R u48 Z2410 48),Z6274,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3380,Z6915,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z574 68),Z4538,Z7442,(R u68 Z574 68)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5414,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2666,Z6486,Z2666,Z2666⟩,⟨Z3625,Z7010,Z3625,Z3625⟩⟩,⟨⟨(R u65 Z840 65),(R Z4933 u79 79),(R Z7560 u64 64),(R u65 Z840 65)⟩,⟨(R u53 Z1877 53),Z5572,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2809 53),Z6704,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3830,Z7107,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R (R Z7136 u30 30) u64 64),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4965 u79 79) u91 91),(R Z7597 u31 31),Z917⟩,⟨Z1995,(R (R Z5700 u102 102) u126 126),Z1995,Z1995⟩,⟨Z2878,Z6736,Z2878,Z2878⟩⟩,⟨⟨Z175,(R Z4174 u86 86),(R Z7239 u31 31),Z175⟩,⟨Z1165,(R (R Z5097 u86 86) u91 91),(R Z7717 u64 64),Z1165⟩,⟨Z2194,(R Z6062 u30 30),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6845 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4364 u91 91) u126 126),(R Z7367 u31 31),(R u65 Z421 65)⟩,⟨Z1355,Z5259,Z1355,Z1355⟩,⟨(R u48 Z2463 48),Z6328,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3465,Z6940,Z3465,Z3465⟩⟩,⟨⟨(R u78 Z631 78),(R Z4634 u109 109),Z7472,(R u78 Z631 78)⟩,⟨(R u106 Z1752 106),(R (R Z5462 u91 91) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2706 124),(R Z6548 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3690,Z7041,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4066 u79 79),(R Z7166 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z5003 u79 79),Z7635,(R u4 Z978 4)⟩,⟨Z2021,Z5802,Z2021,Z2021⟩,⟨Z2902,(R Z6755 u31 31),Z2902,Z2902⟩⟩,⟨⟨Z251,Z4211,Z7266,Z251⟩,⟨(R u32 Z1187 32),(R (R Z5134 u86 86) u102 102),(R Z7746 u30 30),(R u32 Z1187 32)⟩,⟨(R Z2238 u123 123),Z6138,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3246,(R Z6877 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u106 Z476 106),Z4406,Z7405,(R u106 Z476 106)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5332 u109 109),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨Z3538,(R Z6972 u30 30),Z3538,Z3538⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4704 u126 126),(R Z7500 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1814,(R (R Z5501 u91 91) u126 126),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6602,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3741,Z7060,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4107 u79 79),Z7190,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5045 u79 79) u126 126),(R Z7654 u31 31),(R u68 Z1015 68)⟩,⟨(R u48 Z2044 48),(R Z5862 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2922 57),(R Z6783 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z330,(R Z4256 u91 91),Z7295,Z330⟩,⟨Z1235,(R (R Z5171 u86 86) u109 109),(R Z7779 u31 31),Z1235⟩,⟨(R Z2319 u46 46),Z6202,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,Z6901,Z3341,Z3341⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4500 u102 102),Z7426,(R (R Z545 u79 79) u91 91)⟩,⟨Z1498,Z5389,Z1498,Z1498⟩,⟨Z2634,Z6442,Z2634,Z2634⟩,⟨Z3591,(R (R Z6992 u30 30) u31 31),Z3591,Z3591⟩⟩,⟨⟨Z723,(R (R Z4915 u79 79) u86 86),(R (R Z7530 u30 30) u64 64),Z723⟩,⟨(R u68 Z1851 68),(R Z5540 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),Z6656,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3792,Z7080,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4135 u86 86),Z7213,(R u68 Z159 68)⟩,⟨Z1095,(R Z5068 u86 86),Z7680,Z1095⟩,⟨(R u57 Z2099 57),Z6002,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3011 57),Z6818,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4309,(R Z7334 u31 31),(R u68 Z366 68)⟩,⟨Z1302,(R Z5213 u91 91),(R Z7822 u64 64),Z1302⟩,⟨Z2414,(R Z6290 u64 64),Z2414,Z2414⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z583 68),Z4549,(R Z7448 u30 30),(R u68 Z583 68)⟩,⟨Z1659,(R Z5422 u91 91),Z1659,Z1659⟩,⟨Z2672,(R Z6494 u30 30),Z2672,Z2672⟩,⟨Z3637,Z7017,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4940 u79 79) u102 102),Z7571,(R u65 Z851 65)⟩,⟨(R u53 Z1887 53),(R Z5579 u126 126),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2819 53),Z6714,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3835,Z7112,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R (R Z7144 u31 31) u64 64),(R u1 Z16 1)⟩,⟨Z940,(R (R Z4971 u79 79) u109 109),(R Z7611 u64 64),Z940⟩,⟨Z2004,(R Z5717 u109 109),Z2004,Z2004⟩,⟨(R Z2884 u64 64),Z6740,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4184 u86 86) u126 126),Z7246,(R u65 Z202 65)⟩,⟨Z1172,(R (R Z5103 u86 86) u102 102),(R Z7722 u64 64),Z1172⟩,⟨Z2210,Z6078,Z2210,Z2210⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6854 u31 31),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4368 u91 91),(R Z7376 u64 64),(R u65 Z428 65)⟩,⟨(R Z1367 u31 31),Z5281,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6340,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3491,(R Z6945 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z681 78),(R Z4646 u109 109),Z7477,(R u78 Z681 78)⟩,⟨Z1782,(R (R Z5479 u91 91) u126 126),Z1782,Z1782⟩,⟨Z2715,(R Z6562 u30 30),Z2715,Z2715⟩,⟨Z3718,Z7045,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4075 u79 79) u102 102),Z7173,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z5008 u79 79),Z7641,(R u4 Z986 4)⟩,⟨Z2025,(R Z5816 u126 126),Z2025,Z2025⟩,⟨Z2906,Z6762,Z2906,Z2906⟩⟩,⟨⟨Z281,(R Z4224 u109 109),Z7272,Z281⟩,⟨(R u32 Z1197 32),(R Z5142 u86 86),(R Z7754 u30 30),(R u32 Z1197 32)⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨(R Z3259 u123 123),Z6885,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z493,Z4418,(R Z7410 u64 64),Z493⟩,⟨Z1474,(R Z5354 u102 102),Z1474,Z1474⟩,⟨Z2585,(R Z6400 u64 64),Z2585,Z2585⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4716 u126 126),Z7506,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1818,(R (R Z5508 u91 91) u126 126),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6618,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3760,(R Z7067 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4115 u79 79) u126 126),Z7194,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5050 u79 79),(R (R Z7659 u31 31) u64 64),(R u53 Z1027 53)⟩,⟨Z2053,(R Z5871 u126 126),Z2053,Z2053⟩,⟨(R u57 Z2929 57),Z6788,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4282 u109 109),Z7300,(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),(R Z5182 u86 86),(R (R Z7786 u31 31) u64 64),(R u57 Z1245 57)⟩,⟨(R u48 Z2402 48),Z6222,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3355,Z6905,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4508 u102 102) u126 126),Z7432,(R u4 Z554 4)⟩,⟨Z1594,(R (R Z5395 u109 109) u126 126),Z1594,Z1594⟩,⟨Z2646,(R Z6454 u30 30),Z2646,Z2646⟩,⟨Z3596,(R Z6998 u30 30),Z3596,Z3596⟩⟩,⟨⟨Z758,(R (R Z4920 u79 79) u86 86),Z7546,Z758⟩,⟨(R u68 Z1859 68),Z5555,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z6668,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3801,Z7087,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4144 u86 86) u102 102),Z7224,(R u68 Z163 68)⟩,⟨Z1129,(R (R Z5076 u86 86) u102 102),(R (R Z7688 u30 30) u31 31),Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6018,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3015 57),Z6822,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4316 u91 91),Z7341,(R u68 Z373 68)⟩,⟨Z1316,(R (R Z5220 u91 91) u126 126),(R Z7832 u64 64),Z1316⟩,⟨Z2418,Z6302,Z2418,Z2418⟩,⟨Z3417,Z6925,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z592 68),Z4600,(R Z7453 u31 31),(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),(R (R Z5429 u91 91) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u60 60),Z6506,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3644,Z7025,Z3644,Z3644⟩⟩,⟨⟨Z882,(R Z4948 u79 79),Z7576,Z882⟩,⟨(R u117 Z1913 117),(R Z5586 u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2833 117),Z6720,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3861,(R Z7117 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4051 u79 79) u86 86),Z7152,(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R (R Z4977 u79 79) u126 126),Z7620,(R Z964 u91 91)⟩,⟨Z2010,(R Z5731 u109 109),Z2010,Z2010⟩,⟨Z2892,Z6745,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z213 65),(R Z4188 u86 86),(R Z7254 u30 30),(R u65 Z213 65)⟩,⟨Z1177,(R Z5110 u86 86),(R Z7732 u64 64),Z1177⟩,⟨Z2220,(R Z6100 u64 64),Z2220,Z2220⟩,⟨(R (R Z3183 u30 30) u46 46),Z6864,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z440,Z4386,(R Z7391 u64 64),Z440⟩,⟨(R u32 Z1399 32),(R Z5308 u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2507,(R Z6348 u64 64),Z2507,Z2507⟩,⟨Z3501,Z6954,Z3501,Z3501⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4678,Z7486,(R u110 (R u78 Z685 78) 110)⟩,⟨Z1790,(R (R Z5484 u91 91) u109 109),Z1790,Z1790⟩,⟨(R u53 Z2725 53),(R Z6570 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,Z7051,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4088 u79 79),(R Z7178 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R Z5025 u79 79),(R Z7645 u30 30),(R u68 Z999 68)⟩,⟨Z2029,(R Z5828 u109 109),Z2029,Z2029⟩,⟨Z2910,Z6767,Z2910,Z2910⟩⟩,⟨⟨Z303,Z4236,Z7281,Z303⟩,⟨Z1215,(R Z5159 u86 86),(R Z7760 u30 30),Z1215⟩,⟨(R u106 Z2270 106),Z6164,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 Z3295 124),(R Z6891 u30 30),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z514,(R (R Z4484 u102 102) u109 109),Z7415,Z514⟩,⟨Z1479,(R (R Z5361 u102 102) u126 126),Z1479,Z1479⟩,⟨Z2605,(R Z6414 u31 31),Z2605,Z2605⟩,⟨Z3574,(R Z6981 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z707,(R Z4732 u126 126),Z7515,Z707⟩,⟨(R u4 Z1828 4),(R Z5526 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z6630,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3775,Z7071,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4122 u86 86),Z7199,(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z5057 u86 86),(R Z7666 u64 64),(R u117 Z1062 117)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5970,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2942 121),Z6795,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4292,(R Z7306 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),(R (R Z5188 u86 86) u126 126),Z7801,(R u57 Z1254 57)⟩,⟨(R u48 Z2406 48),(R Z6254 u30 30),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3373,Z6909,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z561 4),(R Z4521 u109 109),Z7436,(R u4 Z561 4)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5407,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2661 u123 123),Z6466,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3616,(R Z7003 u31 31),Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z4925 u79 79) u102 102),Z7555,(R u48 (R u32 Z778 32) 48)⟩,⟨(R u68 Z1864 68),(R Z5561 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),Z6680,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3823,(R Z7094 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4157 u86 86) u109 109),(R Z7229 u31 31),(R u68 Z167 68)⟩,⟨(R Z1153 u31 31),(R Z5084 u86 86),(R (R Z7696 u30 30) u64 64),(R Z1153 u31 31)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6028 u64 64),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u124 Z3098 124),(R Z6828 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z384,(R (R Z4338 u91 91) u109 109),Z7351,Z384⟩,⟨Z1326,(R Z5227 u109 109),(R Z7841 u64 64),Z1326⟩,⟨Z2444,(R Z6312 u30 30),Z2444,Z2444⟩,⟨Z3424,Z6932,Z3424,Z3424⟩⟩,⟨⟨Z613,Z4608,(R (R Z7460 u31 31) u64 64),Z613⟩,⟨Z1712,(R (R Z5448 u91 91) u102 102),Z1712,Z1712⟩,⟨(R u124 Z2694 124),Z6524,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3672,(R Z7030 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z890,(R (R (R Z4954 u79 79) u91 91) u102 102),Z7585,Z890⟩,⟨Z1937,(R Z5674 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2843 117),Z6726,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3874,Z7126,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R Z7132 u30 30),(R u1 Z9 1)⟩,⟨Z914,(R (R Z4961 u79 79) u91 91),(R Z7594 u30 30),Z914⟩,⟨Z1984,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z6732,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4167 u86 86),Z7235,(R u68 Z172 68)⟩,⟨Z1161,(R (R Z5093 u86 86) u91 91),Z7706,Z1161⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6052,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z6838 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4354 u91 91),(R (R Z7361 u30 30) u64 64),(R u1 Z396 1)⟩,⟨(R Z1339 u122 122),(R Z5249 u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6322,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3446,(R Z6937 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R Z620 u14 14),(R Z4626 u109 109),Z7466,(R Z620 u14 14)⟩,⟨(R Z1738 u42 42),(R (R Z5456 u91 91) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2703 124),(R (R Z6536 u30 30) u31 31),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3684,Z7038,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4062 u79 79) u91 91),Z7161,(R u65 Z26 65)⟩,⟨Z970,(R (R Z4998 u79 79) u102 102),(R Z7632 u64 64),Z970⟩,⟨Z2016,(R Z5792 u109 109),Z2016,Z2016⟩,⟨Z2898,Z6750,Z2898,Z2898⟩⟩,⟨⟨Z228,Z4200,(R Z7262 u31 31),Z228⟩,⟨Z1182,(R (R Z5129 u86 86) u102 102),(R (R Z7739 u30 30) u31 31),Z1182⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6873 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4402,Z7400,(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5326 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6370,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z6968,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z690 78),Z4694,Z7495,(R u78 Z690 78)⟩,⟨Z1805,(R (R Z5497 u91 91) u126 126),Z1805,Z1805⟩,⟨(R u53 Z2735 53),(R Z6594 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3737,Z7057,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4104 u79 79),(R Z7187 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5034 u79 79) u109 109) u126 126),(R (R Z7651 u30 30) u64 64),(R u68 Z1010 68)⟩,⟨(R u48 Z2038 48),(R Z5855 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2918 57),Z6780,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z323,Z4250,Z7290,Z323⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5167 u86 86) u109 109),(R (R Z7768 u30 30) u64 64),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6178,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3331,Z6898,Z3331,Z3331⟩⟩,⟨⟨(R Z541 u79 79),(R Z4497 u102 102),Z7423,(R Z541 u79 79)⟩,⟨Z1495,Z5384,Z1495,Z1495⟩,⟨(R Z2611 u122 122),Z6428,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3582,Z6989,Z3582,Z3582⟩⟩,⟨⟨Z716,(R (R Z4910 u79 79) u86 86),(R Z7525 u30 30),Z716⟩,⟨(R u4 Z1837 4),(R Z5534 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z6646,Z2753,Z2753⟩,⟨Z3787,Z7076,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4132 u86 86) u91 91),Z7207,(R u4 Z156 4)⟩,⟨(R Z1070 u86 86),(R Z5064 u86 86),Z7676,(R Z1070 u86 86)⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z6805 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4299,(R Z7331 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5207,Z7810,(R u121 Z1280 121)⟩,⟨(R u48 Z2411 48),Z6282,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3382,(R Z6916 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z577 68),Z4540,(R Z7443 u64 64),(R u68 Z577 68)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5417 u126 126),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2667,(R Z6489 u64 64),Z2667,Z2667⟩,⟨Z3632,Z7011,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4935 u79 79) u126 126),(R Z7566 u64 64),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R Z5575 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2810 53),(R Z6706 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3831,(R Z7108 u30 30),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R Z7137 u31 31),(R u1 Z13 1)⟩,⟨Z932,(R (R Z4967 u79 79) u102 102),(R Z7599 u31 31),Z932⟩,⟨Z1998,(R (R Z5703 u102 102) u126 126),Z1998,Z1998⟩,⟨(R Z2880 u64 64),Z6737,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4175 u86 86),Z7240,(R u1 Z176 1)⟩,⟨Z1166,(R (R Z5098 u86 86) u91 91),Z7718,Z1166⟩,⟨Z2196,(R Z6066 u31 31),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6846 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4365 u91 91),(R Z7368 u31 31),(R u65 Z422 65)⟩,⟨(R Z1363 u31 31),(R Z5260 u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u48 Z2472 48),Z6330,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3467,Z6941,Z3467,Z3467⟩⟩,⟨⟨(R u78 Z633 78),(R Z4636 u109 109),(R Z7473 u64 64),(R u78 Z633 78)⟩,⟨(R Z1761 u102 102),(R (R Z5473 u91 91) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2707 124),(R Z6550 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3691,Z7042,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4067 u79 79),Z7170,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z5004 u79 79) u109 109),Z7636,(R u4 Z980 4)⟩,⟨Z2022,Z5806,Z2022,Z2022⟩,⟨Z2903,Z6756,Z2903,Z2903⟩⟩,⟨⟨(R Z254 u14 14),Z4212,Z7269,(R Z254 u14 14)⟩,⟨(R u32 Z1191 32),(R (R (R Z5136 u86 86) u102 102) u126 126),(R (R Z7747 u30 30) u64 64),(R u32 Z1191 32)⟩,⟨(R Z2239 u123 123),Z6142,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3247,(R Z6882 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4407,Z7406,(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5338 u126 126),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2580,Z6392,Z2580,Z2580⟩,⟨Z3539,(R Z6973 u31 31),Z3539,Z3539⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4706,Z7501,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1815,(R Z5502 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2739 117),Z6606,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3756,Z7061,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4108 u79 79),Z7191,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5046 u79 79),(R Z7655 u31 31),(R u68 Z1016 68)⟩,⟨(R u48 Z2045 48),(R Z5864 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2926 57),(R Z6784 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4266 u102 102),Z7296,(R Z332 u79 79)⟩,⟨(R u57 Z1239 57),(R Z5178 u86 86),(R (R Z7781 u31 31) u64 64),(R u57 Z1239 57)⟩,⟨(R Z2320 u46 46),Z6210,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩,⟨⟨Z546,(R (R Z4505 u102 102) u126 126),Z7428,Z546⟩,⟨Z1499,(R Z5391 u109 109),Z1499,Z1499⟩,⟨Z2635,(R Z6446 u64 64),Z2635,Z2635⟩,⟨Z3593,(R Z6993 u30 30),Z3593,Z3593⟩⟩,⟨⟨(R Z728 u31 31),(R (R Z4916 u79 79) u86 86),(R (R Z7538 u31 31) u64 64),(R Z728 u31 31)⟩,⟨(R u68 Z1853 68),(R Z5551 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z6662,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3794,(R Z7081 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4136 u86 86),(R Z7214 u64 64),(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),(R (R Z5071 u86 86) u126 126),(R Z7681 u64 64),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),Z6006,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3012 57),(R Z6819 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4310,Z7337,(R u68 Z367 68)⟩,⟨(R Z1310 u30 30),(R (R Z5214 u91 91) u109 109),Z7824,(R Z1310 u30 30)⟩,⟨Z2415,(R Z6292 u64 64),Z2415,Z2415⟩,⟨Z3412,Z6921,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z586 68),Z4552,(R Z7450 u30 30),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R (R Z5423 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z6496 u30 30),Z2678,Z2678⟩,⟨Z3639,Z7019,Z3639,Z3639⟩⟩,⟨⟨Z859,(R Z4941 u79 79),Z7572,Z859⟩,⟨(R u53 Z1888 53),Z5580,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),Z6716,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,Z7113,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3898 u79 79),Z7146,(R u1 Z17 1)⟩,⟨Z941,(R Z4973 u79 79),Z7613,Z941⟩,⟨Z2005,Z5724,Z2005,Z2005⟩,⟨(R Z2885 u64 64),Z6741,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4185 u86 86),(R Z7247 u64 64),(R u65 Z207 65)⟩,⟨Z1174,(R Z5106 u86 86),Z7724,Z1174⟩,⟨Z2212,Z6092,Z2212,Z2212⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6855 u31 31) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4374 u102 102),Z7386,(R u65 Z430 65)⟩,⟨Z1394,(R Z5288 u109 109),Z1394,Z1394⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6342,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3493,Z6947,Z3493,Z3493⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4648 u109 109),(R Z7478 u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1787,(R Z5480 u91 91),Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,Z7047,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4076 u79 79) u102 102),Z7174,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z5010 u79 79) u126 126),(R Z7642 u64 64),(R u4 Z987 4)⟩,⟨Z2026,(R Z5823 u109 109),Z2026,Z2026⟩,⟨Z2907,(R Z6763 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z290,Z4230,Z7275,Z290⟩,⟨(R u32 Z1200 32),(R Z5144 u86 86),(R Z7756 u30 30),(R u32 Z1200 32)⟩,⟨(R u48 Z2247 48),Z6158,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3260 u123 123),Z6886,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z499,Z4420,Z7411,Z499⟩,⟨Z1475,(R (R Z5355 u102 102) u109 109),Z1475,Z1475⟩,⟨Z2598,Z6402,Z2598,Z2598⟩,⟨Z3566,Z6977,Z3566,Z3566⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4718,Z7510,(R u110 (R u78 Z698 78) 110)⟩,⟨(R u4 Z1822 4),(R Z5521 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z6620,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3761,Z7068,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4116 u79 79) u126 126),Z7195,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5052 u79 79) u126 126),Z7661,(R u53 Z1032 53)⟩,⟨Z2062,Z5895,Z2062,Z2062⟩,⟨(R u121 Z2939 121),Z6790,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4284 u109 109),Z7301,(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z5183 u86 86),(R (R Z7795 u31 31) u64 64),(R u57 Z1248 57)⟩,⟨(R u48 Z2403 48),Z6224,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,Z6906,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z555 4),(R Z4510 u102 102),(R Z7433 u64 64),(R u4 Z555 4)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5396 u109 109),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2649,(R Z6456 u30 30),Z2649,Z2649⟩,⟨Z3613,(R Z6999 u30 30),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z766 32),(R Z4921 u79 79),Z7547,(R u32 Z766 32)⟩,⟨(R u68 Z1860 68),(R Z5557 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z6670 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3803,Z7088,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4148 u86 86),(R Z7226 u64 64),(R u68 Z164 68)⟩,⟨Z1135,(R Z5079 u86 86),(R Z7691 u30 30),Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6020,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u124 Z3095 124),Z6823,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4322 u91 91) u102 102),(R Z7342 u64 64),(R u68 Z377 68)⟩,⟨Z1317,(R Z5223 u102 102),Z7834,Z1317⟩,⟨Z2419,Z6306,Z2419,Z2419⟩,⟨Z3418,Z6926,Z3418,Z3418⟩⟩,⟨⟨Z595,Z4604,(R Z7455 u31 31),Z595⟩,⟨(R u65 Z1698 65),(R (R Z5443 u91 91) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u60 60),Z6510,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3647,(R Z7026 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z885,(R (R Z4950 u79 79) u126 126),(R Z7577 u64 64),Z885⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5659 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2834 117),(R Z6722 u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3866,(R Z7118 u30 30),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4052 u79 79) u86 86),Z7155,(R u65 Z22 65)⟩,⟨Z966,(R Z4978 u79 79),(R Z7622 u64 64),Z966⟩,⟨Z2011,Z5738,Z2011,Z2011⟩,⟨Z2893,Z6746,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z214 65),Z4190,(R Z7255 u30 30),(R u65 Z214 65)⟩,⟨Z1178,(R Z5111 u86 86),(R (R Z7734 u30 30) u31 31),Z1178⟩,⟨Z2222,Z6106,Z2222,Z2222⟩,⟨Z3211,(R Z6868 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z461 u14 14),Z4387,(R Z7396 u64 64),(R Z461 u14 14)⟩,⟨(R u32 Z1400 32),(R Z5312 u126 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,Z6957,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z686 78),Z4679,(R Z7487 u64 64),(R u78 Z686 78)⟩,⟨Z1796,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1796,Z1796⟩,⟨(R u53 Z2728 53),(R Z6578 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3729,(R Z7052 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4090 u79 79) u109 109),(R Z7179 u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5027 u79 79) u126 126),(R Z7646 u30 30),(R u68 Z1002 68)⟩,⟨Z2030,(R (R Z5830 u109 109) u126 126),Z2030,Z2030⟩,⟨Z2911,Z6768,Z2911,Z2911⟩⟩,⟨⟨Z304,Z4238,(R Z7282 u64 64),Z304⟩,⟨Z1218,(R Z5161 u86 86),(R Z7761 u30 30),Z1218⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6166 u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z6892 u31 31),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z515,(R Z4490 u102 102),Z7416,Z515⟩,⟨Z1484,(R Z5362 u102 102),Z1484,Z1484⟩,⟨(R Z2607 u122 122),Z6418,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3575,(R Z6982 u30 30),Z3575,Z3575⟩⟩,⟨⟨Z709,(R (R Z4904 u79 79) u86 86),Z7516,Z709⟩,⟨(R u4 Z1831 4),(R Z5527 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),Z6632,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3778,(R Z7072 u30 30),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4123 u86 86),Z7200,(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R (R Z5058 u86 86) u91 91),Z7667,(R u117 Z1064 117)⟩,⟨(R Z2079 u102 102),Z5972,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2943 121),Z6798,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4294,Z7308,(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z5192 u86 86) u126 126),Z7803,(R u121 Z1268 121)⟩,⟨(R u48 Z2407 48),Z6262,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z563 4),(R Z4524 u109 109),Z7438,(R u4 Z563 4)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5410 u126 126),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2662,Z6470,Z2662,Z2662⟩,⟨Z3617,(R Z7006 u31 31),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4926 u79 79),(R Z7556 u64 64),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1865,(R Z5562 u109 109),Z1865,Z1865⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6682,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3826,Z7095,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4158 u86 86) u109 109),Z7230,(R u68 Z168 68)⟩,⟨Z1156,(R (R Z5086 u86 86) u126 126),(R Z7699 u31 31),Z1156⟩,⟨(R u106 Z2164 106),Z6034,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z6829 u30 30),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z387,(R (R Z4340 u91 91) u109 109),(R Z7352 u64 64),Z387⟩,⟨Z1328,Z5231,(R Z7842 u64 64),Z1328⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6314 u31 31),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3425,Z6933,Z3425,Z3425⟩⟩,⟨⟨Z614,(R Z4614 u126 126),Z7461,Z614⟩,⟨Z1724,(R (R Z5449 u91 91) u102 102),Z1724,Z1724⟩,⟨(R u124 Z2697 124),Z6526,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3674,Z7034,Z3674,Z3674⟩⟩,⟨⟨Z899,(R (R Z4955 u79 79) u91 91),Z7586,Z899⟩,⟨(R Z1945 u46 46),(R Z5676 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),Z6728,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3875,(R Z7127 u64 64),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R Z7134 u30 30),(R u1 Z10 1)⟩,⟨(R Z915 u86 86),(R (R Z4962 u79 79) u91 91),(R Z7595 u30 30),(R Z915 u86 86)⟩,⟨Z1986,(R (R Z5686 u102 102) u109 109),Z1986,Z1986⟩,⟨Z2859,Z6733,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z173 68),(R Z4168 u86 86),Z7236,(R u68 Z173 68)⟩,⟨Z1163,(R (R (R Z5094 u86 86) u91 91) u109 109),Z7710,Z1163⟩,⟨(R (R u106 Z2186 106) u122 122),Z6054,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6839 u30 30) u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4356 u91 91),(R Z7364 u31 31),(R u1 Z398 1)⟩,⟨(R Z1340 u122 122),(R (R Z5250 u102 102) u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u48 Z2459 48),Z6324,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3460,Z6938,Z3460,Z3460⟩⟩,⟨⟨(R Z621 u14 14),(R Z4628 u109 109),(R Z7467 u64 64),(R Z621 u14 14)⟩,⟨(R u106 Z1740 106),(R Z5458 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2704,(R Z6538 u30 30),Z2704,Z2704⟩,⟨Z3686,Z7039,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4064 u79 79) u91 91),(R Z7162 u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5000 u79 79) u102 102) u126 126),(R Z7633 u30 30),(R u4 Z973 4)⟩,⟨Z2018,(R (R Z5794 u109 109) u126 126),Z2018,Z2018⟩,⟨Z2899,Z6752,Z2899,Z2899⟩⟩,⟨⟨(R Z249 u14 14),(R Z4206 u102 102),(R Z7263 u31 31),(R Z249 u14 14)⟩,⟨(R u32 Z1184 32),(R (R (R Z5130 u86 86) u102 102) u109 109),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u32 Z1184 32)⟩,⟨Z2233,Z6126,Z2233,Z2233⟩,⟨(R Z3237 u31 31),Z6875,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u78 Z472 78),Z4404,(R Z7401 u30 30),(R u78 Z472 78)⟩,⟨Z1447,(R Z5328 u102 102),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6374,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,(R Z6970 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4696,Z7496,(R u110 (R u78 Z691 78) 110)⟩,⟨Z1808,(R Z5498 u91 91),Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R (R Z6598 u31 31) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3738,(R Z7058 u30 30),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R Z4105 u79 79),Z7188,Z88⟩,⟨(R u68 Z1012 68),(R (R Z5035 u79 79) u109 109),(R Z7652 u31 31),(R u68 Z1012 68)⟩,⟨(R u48 Z2041 48),Z5856,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2920 57),Z6781,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4252,(R Z7291 u64 64),(R Z328 u79 79)⟩,⟨(R Z1233 u96 96),(R (R Z5168 u86 86) u109 109),(R (R Z7775 u31 31) u64 64),(R Z1233 u96 96)⟩,⟨(R Z2316 u46 46),Z6184,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,Z6899,Z3337,Z3337⟩⟩,⟨⟨(R Z543 u91 91),(R Z4498 u102 102),(R Z7424 u30 30),(R Z543 u91 91)⟩,⟨Z1496,Z5386,Z1496,Z1496⟩,⟨Z2613,Z6430,Z2613,Z2613⟩,⟨Z3586,Z6990,Z3586,Z3586⟩⟩,⟨⟨Z718,(R (R Z4912 u79 79) u86 86),(R Z7528 u30 30),Z718⟩,⟨(R u4 Z1838 4),Z5537,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z6650 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3789,Z7077,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4133 u86 86),Z7209,(R u4 Z157 4)⟩,⟨Z1082,(R (R Z5065 u86 86) u109 109),(R Z7677 u64 64),Z1082⟩,⟨(R u57 Z2095 57),(R Z5990 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),Z6806,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4306 u126 126),Z7332,(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R Z5208 u91 91),Z7820,(R Z1282 u91 91)⟩,⟨Z2412,Z6284,Z2412,Z2412⟩,⟨Z3384,Z6917,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z580 68),(R Z4546 u126 126),(R (R Z7444 u30 30) u31 31),(R u68 Z580 68)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5419 u91 91) u102 102),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2669,(R Z6490 u64 64),Z2669,Z2669⟩,⟨Z3633,(R Z7015 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4937 u79 79) u91 91),Z7567,(R u65 Z845 65)⟩,⟨(R u53 Z1883 53),Z5576,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2817 53),(R Z6708 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3832,(R Z7109 u31 31),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R Z7139 u31 31),(R u1 Z14 1)⟩,⟨Z935,(R Z4968 u79 79),(R Z7602 u31 31),Z935⟩,⟨Z2001,(R Z5704 u102 102),Z2001,Z2001⟩,⟨(R Z2881 u64 64),(R Z6738 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4176 u86 86),Z7242,(R u1 Z180 1)⟩,⟨Z1167,(R (R (R Z5100 u86 86) u91 91) u126 126),Z7720,Z1167⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4366 u91 91),(R (R Z7369 u31 31) u64 64),(R u65 Z424 65)⟩,⟨(R Z1364 u31 31),Z5264,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6332,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3488,Z6943,Z3488,Z3488⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4642 u109 109) u126 126),Z7474,(R (R Z651 u79 79) u109 109)⟩,⟨Z1765,(R Z5476 u91 91),Z1765,Z1765⟩,⟨(R u124 Z2709 124),(R Z6552 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3692,(R Z7043 u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u79 79),(R Z7171 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z5006 u79 79),Z7637,(R u4 Z982 4)⟩,⟨Z2023,Z5810,Z2023,Z2023⟩,⟨Z2904,Z6758,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z256 78),Z4218,Z7270,(R u78 Z256 78)⟩,⟨(R u32 Z1193 32),(R (R Z5137 u86 86) u102 102),(R Z7748 u30 30),(R u32 Z1193 32)⟩,⟨(R Z2240 u123 123),Z6146,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3257,(R Z6883 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u106 Z482 106),(R Z4414 u126 126),Z7408,(R u106 Z482 106)⟩,⟨(R Z1472 u30 30),Z5339,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2581,Z6394,Z2581,Z2581⟩,⟨Z3540,Z6974,Z3540,Z3540⟩⟩,⟨⟨(R u78 Z695 78),Z4708,(R Z7502 u30 30),(R u78 Z695 78)⟩,⟨Z1816,(R (R Z5504 u91 91) u126 126),Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z6608,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3758,Z7062,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4113 u79 79) u126 126),(R Z7192 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z5047 u79 79),(R Z7657 u31 31),Z1018⟩,⟨(R u48 Z2047 48),Z5865,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2927 57),Z6785,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4270,(R Z7297 u30 30),(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),(R Z5179 u86 86),(R Z7782 u31 31),(R u57 Z1242 57)⟩,⟨Z2321,Z6212,Z2321,Z2321⟩,⟨Z3352,Z6903,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4506 u102 102) u126 126),Z7429,(R u4 Z548 4)⟩,⟨(R u78 Z1532 78),(R Z5392 u109 109),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2639,Z6450,Z2639,Z2639⟩,⟨Z3594,(R Z6995 u30 30),Z3594,Z3594⟩⟩,⟨⟨(R Z729 u31 31),(R (R Z4917 u79 79) u86 86),Z7540,(R Z729 u31 31)⟩,⟨(R u68 Z1854 68),Z5553,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z6664,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3797,Z7083,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4142 u86 86) u102 102),Z7215,(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),(R Z5072 u86 86),(R Z7686 u64 64),(R Z1100 u30 30)⟩,⟨(R u57 Z2102 57),Z6008,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),(R Z6820 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4311,Z7338,(R u68 Z371 68)⟩,⟨(R Z1311 u30 30),(R Z5216 u91 91),(R Z7826 u64 64),(R Z1311 u30 30)⟩,⟨Z2416,Z6294,Z2416,Z2416⟩,⟨Z3413,(R Z6922 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z589 68),(R Z4590 u109 109),(R Z7451 u30 30),(R u68 Z589 68)⟩,⟨Z1680,(R Z5425 u91 91),Z1680,Z1680⟩,⟨Z2679,(R Z6498 u31 31),Z2679,Z2679⟩,⟨Z3641,(R Z7021 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z864,(R Z4943 u79 79),Z7573,Z864⟩,⟨(R u53 Z1891 53),(R Z5582 u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),Z6718,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3841,Z7115,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4049 u79 79) u86 86),Z7147,(R u1 Z18 1)⟩,⟨Z950,(R Z4974 u79 79),Z7615,Z950⟩,⟨Z2007,(R Z5728 u109 109),Z2007,Z2007⟩,⟨Z2890,Z6742,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z208 65),(R Z4186 u86 86),(R (R Z7248 u30 30) u31 31),(R u65 Z208 65)⟩,⟨Z1175,(R (R Z5107 u86 86) u109 109),Z7730,Z1175⟩,⟨Z2215,Z6094,Z2215,Z2215⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6862 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R Z7387 u64 64),(R u65 Z431 65)⟩,⟨(R u32 Z1395 32),(R Z5291 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6344,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3495,Z6948,Z3495,Z3495⟩⟩,⟨⟨(R u78 Z683 78),Z4674,Z7481,(R u78 Z683 78)⟩,⟨Z1788,(R (R Z5482 u91 91) u109 109),Z1788,Z1788⟩,⟨(R u53 Z2722 53),(R (R Z6567 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3722,Z7048,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4080 u79 79),Z7176,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z5011 u79 79),(R (R Z7643 u30 30) u31 31),(R u4 Z989 4)⟩,⟨Z2027,(R (R Z5826 u109 109) u126 126),Z2027,Z2027⟩,⟨Z2908,Z6764,Z2908,Z2908⟩⟩,⟨⟨Z301,Z4232,(R Z7277 u64 64),Z301⟩,⟨(R u32 Z1202 32),(R (R Z5146 u86 86) u126 126),(R Z7757 u30 30),(R u32 Z1202 32)⟩,⟨(R u48 Z2249 48),Z6160,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3261,Z6889,Z3261,Z3261⟩⟩,⟨⟨Z505,(R Z4478 u102 102),Z7412,Z505⟩,⟨Z1476,(R Z5357 u102 102),Z1476,Z1476⟩,⟨Z2599,Z6406,Z2599,Z2599⟩,⟨Z3568,Z6979,Z3568,Z3568⟩⟩,⟨⟨(R u78 Z699 78),Z4720,(R Z7511 u64 64),(R u78 Z699 78)⟩,⟨(R u4 Z1825 4),(R Z5523 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z6622,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3762,Z7069,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4118 u79 79),Z7196,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5053 u79 79),Z7662,(R u53 Z1038 53)⟩,⟨Z2066,Z5954,Z2066,Z2066⟩,⟨(R u121 Z2940 121),Z6791,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4290,Z7304,(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),(R (R Z5185 u86 86) u126 126),(R (R Z7796 u31 31) u64 64),(R u57 Z1250 57)⟩,⟨(R u48 Z2404 48),Z6234,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,(R Z6907 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z557 4),(R Z4512 u102 102),(R Z7434 u30 30),(R u4 Z557 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5404,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2658,(R Z6458 u31 31),Z2658,Z2658⟩,⟨Z3614,(R (R Z7000 u30 30) u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R (R Z4922 u79 79) u91 91),(R Z7551 u64 64),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u68 Z1862 68),Z5558,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z6672 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3806,Z7089,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4154 u86 86),Z7227,(R u68 Z165 68)⟩,⟨Z1141,(R (R Z5080 u86 86) u109 109),(R Z7694 u30 30),Z1141⟩,⟨(R u121 Z2123 121),Z6022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3096 124),Z6824,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4328 u91 91),Z7347,(R u68 Z378 68)⟩,⟨Z1319,Z5224,Z7835,Z1319⟩,⟨Z2420,Z6308,Z2420,Z2420⟩,⟨Z3420,Z6930,Z3420,Z3420⟩⟩,⟨⟨Z599,Z4605,(R Z7458 u31 31),Z599⟩,⟨(R u65 Z1700 65),(R (R Z5445 u91 91) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u60 60),Z6512,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3651,Z7028,Z3651,Z3651⟩⟩,⟨⟨Z887,(R Z4951 u79 79),(R Z7579 u31 31),Z887⟩,⟨Z1928,(R (R Z5661 u102 102) u126 126),Z1928,Z1928⟩,⟨(R u117 Z2835 117),Z6724,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3868,Z7120,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u79 79),(R Z7157 u64 64),(R u65 Z23 65)⟩,⟨(R Z967 u91 91),(R (R Z4991 u79 79) u102 102),Z7624,(R Z967 u91 91)⟩,⟨Z2012,Z5743,Z2012,Z2012⟩,⟨Z2895,(R Z6747 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z218 65),(R Z4194 u91 91),(R (R Z7256 u30 30) u64 64),(R u65 Z218 65)⟩,⟨Z1179,(R (R Z5113 u86 86) u126 126),(R (R Z7735 u30 30) u31 31),Z1179⟩,⟨Z2224,Z6110,Z2224,Z2224⟩,⟨(R Z3232 u64 64),Z6869,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4390 u109 109),(R Z7397 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1418 u60 60),(R Z5313 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6354,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,(R Z6958 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4686 u126 126),(R Z7488 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1797,(R (R Z5487 u91 91) u109 109),Z1797,Z1797⟩,⟨(R u53 Z2729 53),(R Z6580 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3732,Z7053,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4092 u79 79) u109 109),Z7181,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5028 u79 79),(R Z7647 u30 30),(R u68 Z1004 68)⟩,⟨(R u48 Z2032 48),(R (R Z5833 u109 109) u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2914 57),Z6776,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z306,Z4240,Z7284,Z306⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5163 u86 86) u126 126),(R (R Z7762 u30 30) u64 64),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u124 Z2276 124),(R Z6168 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3317,Z6893,Z3317,Z3317⟩⟩,⟨⟨Z517,(R Z4491 u102 102),Z7420,Z517⟩,⟨Z1485,Z5368,Z1485,Z1485⟩,⟨(R Z2608 u122 122),Z6422,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3577,Z6984,Z3577,Z3577⟩⟩,⟨⟨Z710,(R (R (R Z4906 u79 79) u86 86) u91 91),Z7520,Z710⟩,⟨(R u4 Z1833 4),(R Z5528 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),Z6634,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3780,(R Z7073 u31 31),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4124 u86 86),(R Z7201 u64 64),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z5059 u86 86),(R Z7672 u64 64),(R u117 Z1065 117)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5974,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2944 121),Z6800,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4296,(R Z7319 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5194,Z7806,(R u121 Z1270 121)⟩,⟨(R u48 Z2408 48),Z6266,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3376,Z6911,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z564 4),Z4532,Z7439,(R u4 Z564 4)⟩,⟨(R u32 Z1623 32),Z5411,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2663 u123 123),Z6482,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3619,(R Z7007 u31 31),Z3619,Z3619⟩⟩,⟨⟨Z811,(R Z4928 u79 79),Z7558,Z811⟩,⟨Z1871,(R (R Z5564 u109 109) u126 126),Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z6686 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3827,Z7105,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4159 u86 86) u109 109),Z7231,(R u68 Z169 68)⟩,⟨Z1157,(R Z5087 u86 86),(R Z7702 u31 31),Z1157⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6042,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z6831,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u91 91),(R (R Z7353 u30 30) u31 31),(R u1 Z389 1)⟩,⟨(R Z1336 u122 122),(R Z5233 u126 126),Z7846,(R Z1336 u122 122)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z6316 u31 31),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3427,Z6934,Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z4616 u126 126),Z7462,Z615⟩,⟨(R Z1734 u42 42),(R (R Z5450 u91 91) u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2699,(R Z6530 u64 64),Z2699,Z2699⟩,⟨Z3675,(R Z7035 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z905,(R (R Z4957 u79 79) u91 91),(R Z7587 u64 64),Z905⟩,⟨(R Z1948 u46 46),(R (R Z5678 u102 102) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),Z6729,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3876,(R (R Z7128 u30 30) u31 31),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36168 ok36168)
